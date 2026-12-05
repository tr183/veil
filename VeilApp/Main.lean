/-
veil-kernel: replay a log through the admission kernel `Veil.KernelExec.xstep`, natively.
`Veil.Capstone.xstep_eq` proves that `xstep` is `Veil.KernelLimits.step`. This file only reads and prints.

    veil-kernel LOG

LOG is a text file, one entry a line, fields separated by spaces; blank lines and lines beginning with `#` are skipped.
The first entry must be `params n m c u_0 … u_{n−1}`, the second `init remaining` (a fresh ledger with that allowance:
nothing allotted, threshold and limits zero, no party held or gone). Then, one entry a line:

    round a θ e_0 … e_{n−1} D_0 … D_{n−1}      the event newRound a θ e D
    admit p x | refer p | resolve p | exit p    the other kernel events
    skip WORD …                                 an entry of the log that is not a kernel event

Every number is a natural number written in plain ASCII digits: no sign, no digit separator (`1_0` is not read).

For each entry after `init` the program prints one line: its index among the entries (from 0), its kind, the verdict
(`ACCEPT`, `REFUSE`, or `SKIP`), and the state after it: `remaining spent allot` and the admitted exposures, comma
separated. A refused event changes nothing and the replay goes on. A line it cannot read is reported as `BAD` and the
exit status is 2; otherwise it is 0.
-/
import Veil.KernelExec

open Veil.KernelExec

/-- The fields of a line. -/
def fields (s : String) : List String :=
  (s.splitOn " ").filter (fun w => w ≠ "")

/-- A natural number written in plain ASCII digits, or `none`. `String.toNat?` alone also reads digit separators
(`1_0` as `10`); a field with any character other than `0` to `9`, or an empty one, is refused. -/
def nat? (s : String) : Option Nat :=
  if !s.isEmpty && s.all Char.isDigit then s.toNat? else none

-- Tests, run when the program is built: digit separators and other characters are refused.
#guard nat? "10" == some 10
#guard nat? "0" == some 0
#guard nat? "1_0" == none
#guard nat? "_10" == none
#guard nat? "10_" == none
#guard nat? "" == none
#guard nat? "+1" == none
#guard nat? "-1" == none
#guard nat? "１" == none

/-- A list of natural numbers, or `none` if one field is not one. -/
def nats? : List String → Option (List Nat)
  | [] => some []
  | w :: ws => match nat? w, nats? ws with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- A vector over `Fin n` from a list of `n` numbers. -/
def vec (n : Nat) (xs : List Nat) : Fin n → Nat := fun i => xs.getD i.val 0

/-- A party `p < n`, or `none`. -/
def party? (n : Nat) (w : String) : Option (Fin n) :=
  match nat? w with
  | some p => if h : p < n then some ⟨p, h⟩ else none
  | none => none

/-- An entry read as a kernel event (`some (some e)`), a skipped entry (`some none`), or unreadable (`none`). -/
def parse (n : Nat) : List String → Option (Option (XEvent n))
  | "round" :: rest =>
    match nats? rest with
    | some (a :: θ :: xs) =>
      if xs.length = 2 * n then some (some (.newRound a θ (vec n (xs.take n)) (vec n (xs.drop n)))) else none
    | _ => none
  | ["admit", p, x] => match party? n p, nat? x with
    | some p, some x => some (some (.admit p x))
    | _, _ => none
  | ["refer", p] => (party? n p).map fun p => some (.refer p)
  | ["resolve", p] => (party? n p).map fun p => some (.resolve p)
  | ["exit", p] => (party? n p).map fun p => some (.exit p)
  | "skip" :: _ => some none
  | _ => none

/-- The state as printed: `remaining spent allot exp_0,…,exp_{n−1}`. -/
def render (n : Nat) (s : XState n) : String :=
  s!"{s.remaining} {s.spent} {s.allot} " ++ ",".intercalate ((List.finRange n).map fun p => toString (s.exp p))

/-- Replay the entries after `params` and `init`. -/
def replay (n : Nat) (P : XParams n) (s0 : XState n) (entries : List (List String)) : IO UInt32 := do
  let mut s := s0
  let mut i := 0
  let mut bad := false
  for ws in entries do
    let kind := match ws with
      | "skip" :: k :: _ => k
      | w :: _ => w
      | [] => "?"
    match parse n ws with
    | none =>
      IO.println s!"{i} {kind} BAD {render n s}"
      bad := true
    | some none => IO.println s!"{i} {kind} SKIP {render n s}"
    | some (some e) =>
      match xstep P s e with
      | some s' =>
        s := s'
        IO.println s!"{i} {kind} ACCEPT {render n s}"
      | none => IO.println s!"{i} {kind} REFUSE {render n s}"
    i := i + 1
  return (if bad then 2 else 0)

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let lines ← IO.FS.lines path
    let entries := (lines.toList.map fields).filter fun ws =>
      match ws with
      | [] => false
      | w :: _ => !w.startsWith "#"
    match entries with
    | ("params" :: nw :: mw :: cw :: us) :: ["init", rw] :: rest =>
      match nat? nw, nat? mw, nat? cw, nats? us, nat? rw with
      | some n, some m, some c, some u, some r =>
        if u.length = n then
          let P : XParams n := ⟨m, c, vec n u⟩
          let s0 : XState n := ⟨r, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩
          replay n P s0 rest
        else
          IO.eprintln "params: the number of u values is not n"
          return 2
      | _, _, _, _, _ =>
        IO.eprintln "params or init: not natural numbers"
        return 2
    | _ =>
      IO.eprintln "the log must begin with `params n m c u...` and `init remaining`"
      return 2
  | _ =>
    IO.eprintln "usage: veil-kernel LOG"
    return 2
