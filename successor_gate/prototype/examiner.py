"""One instance of an examiner: it sees one system, names the place of a fault or nothing, and ends. The stand-in systems
are lists of 4,096 numbers; a fault is one number that is too large. argv: threshold."""
import sys,array
w=array.array('h'); w.frombytes(sys.stdin.buffer.read()); i=max(range(len(w)),key=lambda k:abs(w[k])); print(i if abs(w[i])>int(sys.argv[1]) else 'none')
