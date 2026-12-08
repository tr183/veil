/-
veil: the admission kernel with a limit for each party, written for native execution (Section 12; Appendix D; supplement
Section S1). STATEMENTS, 5 December 2026.
The proof file `Veil/KernelExec.lean` repeats every definition word for word; it has no theorems. It imports nothing
but Lean's core library, so that the program `veil-kernel` (VeilApp/Main.lean), which imports it, compiles to a native
binary without compiling mathlib. Its step, `xstep`, is `Veil.KernelLimits.step` written over core's lists: a sum over
`Fin n` is the sum of the list `List.finRange n`, and `Function.update` is `upd`. `Veil.Capstone.xstep_eq` proves that
`xstep` is `Veil.KernelLimits.step` read through the conversions `Veil.Capstone.toXState`, `toXParams` and `toXEvent`,
and `Veil.Capstone.xrun_eq` the same for traces, so the binary computes the function whose properties
`Veil.KernelLimits` and `Veil.BottleneckII` prove. `xreplay` is the replay the binary prints: each event's verdict, a
refused event changing nothing and the replay going on, as the auditor of Appendix D replays a log.
-/

namespace Veil.KernelExec

/-- The certified inputs a round is checked against, as in `Veil.Kernel.Params`: the adversary's size `m`, the certified
deliberate hazard `c` per unit of exposure, and each party's certified own hazard `u p` per unit. -/
structure XParams (n : Nat) where
  m : Nat
  c : Nat
  u : Fin n → Nat

/-- The kernel's state, field for field as in `Veil.KernelLimits.State`. -/
structure XState (n : Nat) where
  remaining : Nat
  spent : Nat
  allot : Nat
  thr : Nat
  lim : Fin n → Nat
  dem : Fin n → Nat
  exp : Fin n → Nat
  held : Fin n → Bool
  gone : Fin n → Bool

/-- The events, as in `Veil.KernelLimits.Event`. There is no event that credits the ledger. -/
inductive XEvent (n : Nat) where
  | newRound (a θ : Nat) (e D : Fin n → Nat)
  | admit (p : Fin n) (x : Nat)
  | refer (p : Fin n)
  | resolve (p : Fin n)
  | exit (p : Fin n)

/-- The sum of `f` over the parties `0, …, n − 1`, as the sum of a list. -/
def fsum (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

/-- `f` with the value at `p` replaced by `v`. -/
def upd {γ : Type} {n : Nat} (f : Fin n → γ) (p : Fin n) (v : γ) : Fin n → γ :=
  fun q => if q = p then v else f q

/-- The certificate `c·(m·θ + Σ_p (e p − θ)⁺) + Σ_p u p · e p`, as `Veil.KernelLimits.lpCost`. -/
def xlpCost {n : Nat} (P : XParams n) (θ : Nat) (e : Fin n → Nat) : Nat :=
  P.c * (P.m * θ + fsum n (fun p => e p - θ)) + fsum n (fun p => P.u p * e p)

/-- One step, as `Veil.KernelLimits.step`: `none` is a refusal, and a refused event changes nothing. -/
def xstep {n : Nat} (P : XParams n) (s : XState n) : XEvent n → Option (XState n)
  | .newRound a θ e D =>
      if a ≤ s.remaining ∧ xlpCost P θ e ≤ a then
        some { s with remaining := s.remaining - a, spent := s.spent + a, allot := a, thr := θ, lim := e, dem := D,
                      exp := fun _ => 0 }
      else none
  | .admit p x =>
      if s.held p = false ∧ s.gone p = false ∧ s.exp p + x ≤ min (s.dem p) (s.lim p) then
        some { s with exp := upd s.exp p (s.exp p + x) }
      else none
  | .refer p => some { s with held := upd s.held p true }
  | .resolve p => some { s with held := upd s.held p false }
  | .exit p => if s.held p = false then some { s with gone := upd s.gone p true } else none

/-- A trace is accepted when every event in it is; the run stops at the first refusal, as `Veil.KernelLimits.run`. -/
def xrun {n : Nat} (P : XParams n) : XState n → List (XEvent n) → Option (XState n)
  | s, [] => some s
  | s, e :: es =>
    match xstep P s e with
    | none => none
    | some s' => xrun P s' es

/-- The replay of a log: for each event, whether the kernel accepts it, and the state after it; a refused event changes
nothing and the replay goes on. -/
def xreplay {n : Nat} (P : XParams n) : XState n → List (XEvent n) → List (Bool × XState n)
  | _, [] => []
  | s, e :: es =>
    match xstep P s e with
    | none => (false, s) :: xreplay P s es
    | some s' => (true, s') :: xreplay P s' es

end Veil.KernelExec
