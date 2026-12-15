import GLforall
open GL

-- Traverse every node. A cancellation or an infinitary rule fails the check.
def nodes {H : Hyper} (d : Proof H) : Option Nat :=
  match d with
  | .id _ | .empty | .bot _ => some 1
  | .cancel .. | .approx .. => none
  | .perm _ p | .exchange _ p | .ec p | .ew _ p | .wl _ p | .split p
  | .impL p | .exR _ p | .exL p => (nodes p).map Nat.succ
  | .mix p r | .impR p r => do return (← nodes p) + (← nodes r) + 1

def testRun (S : List Sequent) (π : Proof (signed S)) (i : Nat) : Option Nat :=
  match (eliminate S π).val with
  | .approx f => nodes (f i)
  | _ => none

def checkTree (label : String) (result : Option Nat) : IO Unit := do
  match result with
  | none => throw (IO.userError (label ++ " failed"))
  | some count => IO.println s!"{label}  {count} nodes"

#eval checkTree "source approximation" (testRun [([],[])] sample 2)
#eval checkTree "atomic identity" (testRun [([unary 0],[unary 0])] (.id _) 1)
#eval checkTree "implication right" (testRun [([],[.imp .bot .bot])] (.impR (.id .bot) .empty) 1)
#eval checkTree "existential right" (testRun [([],[.ex (.imp .bot .bot)])] (.exR (A := .imp .bot .bot) (.var 0) (.impR (.id .bot) .empty)) 0)

def witness : Proof (signed [([unary 1],[.ex (unary 0)])]) :=
  .cancel (.ex (unary 0)) (.mix (x := [(.ex (unary 0),-1),(.ex (unary 0),1)])
    (y := [(unary 1,-1),(.ex (unary 0),1)]) (.id _)
    (.exchange (.swap _ _ []) (.exR (x := [(unary 1,-1)]) (A := unary 0) (.var 1)
      (.exchange (.swap _ _ []) (.id (unary 1))))))

#eval checkTree "quantified cancellation" (testRun [([unary 1],[.ex (unary 0)])] witness 0)
#eval checkTree "existential identity" (testRun [([.ex .bot],[.ex .bot])] (.id _) 0)

def opposed : Proof (signed [([unary 0],[unary 1]),([unary 1],[unary 0])]) :=
  .split (.exchange (List.Perm.cons _ ((List.perm_append_comm (l₁ := [(unary 0,(1:Int))])
    (l₂ := [(unary 1,-1),(unary 1,1)])).trans (.swap _ _ _)))
    (.mix (x := [(unary 0,-1),(unary 0,1)]) (y := [(unary 1,-1),(unary 1,1)])
      (.id _) (.id _)))

#eval checkTree "opposed atomic rows" (testRun [([unary 0],[unary 1]),([unary 1],[unary 0])] opposed 1)

-- The first grid trial may assign P(0) a worse value than P(1).
-- Force the simulator to cross both special rules before reading the witness.
def repeatProof {x : Row} (d : Proof [x]) (k : Nat) : Proof [copies k x] :=
  match k with
  | 0 => .empty
  | k+1 => .mix d (repeatProof d k)

def wrapped : Proof (signed [([unary 1],[.ex (unary 0)])]) :=
  .approx (fun i => .wl .bot (repeatProof witness (i+1)))

#eval checkTree "approximation over cancellation" (testRun [([unary 1],[.ex (unary 0)])] wrapped 0)
#eval checkTree "existential left" (testRun [([.ex .bot],[.bot])] (.exL (A := .bot) (x := [(.bot,1)]) (G := []) (.id _)) 0)


#eval checkTree "implication left" (testRun [([.imp .bot .bot],[])]
  (.impL (x := []) (G := []) (.ew _ .empty)) 0)

#eval checkTree "bound-variable identity" (testRun [([Examples.E],[Examples.E])] Examples.identity 0)
