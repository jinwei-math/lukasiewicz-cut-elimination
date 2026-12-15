import GLforall.Matrix
import GLforall.Checks
namespace GL.Examples

noncomputable def approximation (q : Nat) : LK [] [hyper q [[]]] :=
  LK.compile sample q

def P := unary 0
def E := Form.ex P
def identity : Proof [[(E,-1),(E,1)]] :=
  .exL (A := P) (x := [(E,1)]) (G := [])
    (.exchange (.swap _ _ []) (.exR (A := P) (x := [(P,-1)]) (.var 0)
      (.exchange (.swap _ _ []) (.id P))))

noncomputable def quantified (q : Nat) : LK [] [hyper q [[(E,-1),(E,1)]]] :=
  LK.compile identity q

-- First branch on bottom → bottom. Both children still contain the same
-- existential formula, so the subsequent level must bind a single variable.
def B := Form.imp P P
def X := Form.ex B
def I := Form.imp .bot .bot
def root : Hyper := [[(I,1),(X,1)]]
def px : Proof [[(X,1)]] :=
  .exR (x := []) (A := B) (.app 0 0 Fin.elim0)
    (.impR (.id _) .empty)
def input : Proof root :=
  .impR (A := .bot) (B := .bot) (x := [(X,1)])
    (.mix (x := [(.bot,-1),(.bot,1)]) (y := [(X,1)]) (.id .bot) px) px

def tails : Row := [(.bot,-1),(.bot,1)]
def fork : Frontier := [[tails ++ [(X,1)]], [[(X,1)]]]
def aligned : Frontier := [[(X,1)::tails], [[(X,1)]]]
def opened : Frontier := [[(B,1)::tails], [[(B,1)]]]
def leaves : Frontier := [[(P,-1)::(P,1)::tails], [tails], [[(P,-1),(P,1)]], [[]]]

def splitLevel : Level none [root] fork :=
  .impR (G := []) (x := [(X,1)]) .bot .bot .nil

def alignLevel : Level none fork aligned :=
  .exchange (G := []) (x := tails ++ [(X,1)]) (y := (X,1)::tails)
    List.perm_middle (.keep _ .nil)

def shared : Level (some B) aligned opened :=
  .exR (G := []) (x := tails) (.exR (G := []) (x := []) .nil)

def lastLevel : Level none opened leaves :=
  .impR (G := []) (x := tails) P P (.impR (G := []) (x := []) P P .nil)

def route : Route [root] leaves 1 :=
  .plain splitLevel (.plain alignLevel (.witness shared (.plain lastLevel .done)))

theorem leaves_atomic : atomicFront leaves := by
  simp [atomicFront,atomicHyper,atomicRow,leaves,tails,P,unary,atomic]
  grind

noncomputable def branching (q : Nat) : MatrixProof q 1 leaves :=
  compileMatrix input route leaves_atomic q

-- The zero grid forces the top-index default-witness branch.
noncomputable example : LK [] [.ex (conj 0 leaves)] := (branching 0).proof
noncomputable example : LK [] [.ex (conj 3 leaves)] := (branching 3).proof
end GL.Examples
