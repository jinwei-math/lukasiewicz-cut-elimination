# Approximate cut elimination for first-order Łukasiewicz hypersequents

Read the [paper (PDF)](output/pdf/Constructive-Cut-Elimination.pdf) or open the [editable Typst source](output/pdf/Constructive-Cut-Elimination.typ).

## Result

Let $\pi$ be a well-founded proof of $H$ using the rules of GŁ∀, cancellation and infinitary approximation. For every integer $n\ge1$ there exists a **finite GŁ∀ derivation** of $H_{1/n}$ containing neither cancellation nor infinitary approximation. Taking these derivations as the premises of a single final approximation rule yields an exact infinitary proof of $H$.

This statement is checked in Lean 4.36.0 for the standalone calculus in [Proof.lean](GLforall/Proof.lean). It allows unrestricted quantifier alternation and even open end sequents. The public transformation now computes proof objects directly. Its Lean axiom dependencies are propext and Quot.sound. It does not assert local cut reduction, termination of a reduction relation, or exact finitary elimination.

[Main.lean](GLforall/Main.lean) gives the interface for ordinary lists of antecedent and succedent formulas.

~~~lean
theorem cut_elimination (S : List Sequent) (π : Proof (signed S)) (n : Nat) (hn : 0 < n) :
    ∃ d : Proof ((signed S).map (apx n)), finitary d
~~~

GL.eliminate packages the exact proof and a certificate that each immediate premise of its root is finitary. GL.approximant computes the finite proof at a specified positive index. In the signed representation the condition GL.ordinaryH requires every occurrence to have coefficient $-1$ or $+1$. GL.signed_ordinary discharges this automatically for lists of sequents. It places no restriction on the cut formulas of the source proof.

## Checking the project

Run in the directory containing lakefile.toml with Lean 4.36.0 and Lake. The only library import outside the project is Std.

~~~text
lake build
lake env lean CheckDirect.lean
lake env lean RunDirect.lean
lake env lean Audit.lean
~~~

[Audit.txt](Audit.txt) records the exact declarations and axiom dependencies. [CheckDirect.lean](CheckDirect.lean) rejects any axiom beyond propext and Quot.sound in the public transformation and its main stages. [RunDirect.lean](RunDirect.lean) computes eleven examples and traverses the selected trees, failing on either forbidden constructor. The older classical proofs remain in the full audit. [FinalChecks.lean](GLforall/FinalChecks.lean) includes the alternating example $\exists x\forall y(P(x)\to P(y))$, a source proof containing cancellation and approximation, and two opposed atomic components. [LK-and-witnesses.md](LK-and-witnesses.md) explains the separate classical compilation and Herbrand results.

## Calculus and notation

The reference is [Jin Wei, Approximate Completeness of Hypersequent Calculus for First-Order Łukasiewicz Logic](https://arxiv.org/pdf/2412.04843), especially Definitions 2.7, 2.8 and 2.11–2.13 and Lemmas 4.6–4.8 in the PDF consulted. A component $x=(\Gamma\Rightarrow\Delta)$ is represented by a list of signed occurrences. A left occurrence carries $-1$ and a right occurrence $+1$. The sum $S(x)$ is the right sum minus the left sum. Repetitions count separately. A hypersequent succeeds if at least one component has sum at most zero. The empty hypersequent fails. Permutations inside and between components are explicit rules.

The syntax uses de Bruijn indices and finite argument vectors. A function or predicate is identified by its arity and a natural number. The existential-left premise shifts the old context up by one and uses index zero for the new parameter. The variable domain of the countermodel consists of syntactic terms, with variables interpreted by themselves and function symbols interpreted by term formation.

Cancellation deletes the same formula once from each side of a component. The approximation rule has one premise for each positive integer. Its $n$th premise replaces each row $x$ by a left bottom and $n$ copies of $x$. The tree predicate GL.finitary in [CutFree.lean](GLforall/CutFree.lean) rejects both special constructors and checks every premise of every remaining rule. All remaining constructors have finite arity. Well-foundedness and finite branching imply finiteness.

## Direct constructive proof

### Statement and computational meaning

For an ordinary hypersequent $H$, a proof $\pi$ of $H$, and $n>0$, the following function returns a derivation paired with a proof that every node belongs to the finitary calculus.

~~~lean
def approximant {H : Hyper} (π : Proof H) (o : ordinaryH H)
    (n : Nat) (hn : 0 < n) :
    {p : Proof (H.map (apx n)) // finitary p}
~~~

The implementation is [GL.Direct.approximant](GLforall/Direct.lean). The public wrapper in [Elimination.lean](GLforall/Elimination.lean) preserves the original type. GL.normalize and GL.eliminate put one approximation rule above the computed family. The type of the input allows arbitrary well-founded infinitary proofs. Computation is relative to the functions supplying their premises. For example, a noncomputable source obtained by classical choice cannot in general be evaluated by Lean. The algorithm can produce very large intermediate contexts and trees. There is no efficiency claim.

### 1. Fix the precision

Write $S_v(x)=\sum_{(A,c)\in x} c\,v(A)$, counting each occurrence. Let $m$ sum the absolute coefficients and $c(x)$ count the connectives. Use

$M=\max_{x\in H}(m(x)+c(x)),\qquad q=\max(1,nM).$

At every input approximation node, [specialize](GLforall/Proof.lean) keeps just its premise of multiplicity $q+1$ (function argument $q$). A strictly positive integer total $d$ remains strictly positive because $(q+1)d-q\ge1$. With multiplicity $q$ this fails at $d=1$. The specialized proof has only finitary branching. The rest of the argument works over indices $0,\ldots,q$ with bottom valued at $q$.

### 2. Combine finite case distinctions without a new proof rule

An expansion tree has logical steps, a step that selects a row and keeps a copy in the context, and leaves. At a leaf $J$, every assignment of grid values to syntactic atoms must give some ordinary atomic $x\in J$ with $nm(x)\le q$ and $S_v(x)\le0$. The winning row may depend on the assignment. The leaves will be compiled into ordinary proofs in Step 5.

A world consists of a list $G$ of available rows and a condition $P$ on assignments. Extensions add available rows and strengthen the condition. A solution for this world is a function. Given any context $K$ containing $G$, it builds an expansion tree for $K$ using a continuation that will finish any larger $J$ once every assignment satisfying $P$ has a winning row there. Row inclusion here means membership inclusion. Weakening and contraction account for multiplicities of whole rows.

Suppose two solutions cover $P\land D$ and $P\land\neg D$ for a decidable test $D$. Run the first. Whenever it returns a larger context, run the second there. The second keeps all rows already obtained, so the first guarantee still holds. Split on $D$ to obtain the guarantee for $P$ and invoke the original continuation. This is [fork](GLforall/Dialogue.lean). It gives a finite split over the $q+1$ possible values of any atom. The resulting tree contains no case-split rule on truth values.

### 3. Compute existential witnesses on demand

The type [At](GLforall/Realize.lean) records evidence for assigning index $i$ to $A$ in a world. For atoms this is agreement on all assignments satisfying the condition. For bottom it is $i=q$. For implication it contains evidence for both arguments and the equation $i=\max(k-j,0)$. For $\exists B$ it contains a term $t$ with evidence for $B[t]$ at $i$, and an operation which, given evidence for any $B[s]$ at $j<i$ in any extension, returns a solution in that extension.

To supply existential evidence to a continuation, first evaluate $B$ at a dummy variable. Pass this candidate to the continuation. If the continuation ever exhibits a smaller instance, restart it in the extended world with that instance. Each restart strictly decreases the candidate index. Formula recursion terminates separately because every instance of the body has fewer connectives. Thus no enumeration of the term domain or decision about an infinite minimum is needed. Two incompatible indices for a formula give a solution by induction on the formula. In the existential case the lower witness challenges the higher candidate. [Table.lean](GLforall/Table.lean) uses this operation to keep earlier entries stable, including when substitution identifies formulas.

### 4. Use the input proof and build the tree

[simulate](GLforall/Simulate.lean) recursively turns a table rejecting every row of a substituted input conclusion into a solution. Rejection means that each row is loaded and its total is strictly positive. Identity, empty and bottom axioms make this impossible. Exchange preserves sums. Weakening, contraction and splitting transfer rejection to their premises. For mix a positive sum has a positive summand. Cancellation asks for the deleted formula once and adds opposite signed occurrences with that same value. The approximation calculation is Step 1.

For implication right the parent total is the maximum of the two premise totals, so choose a positive one. For implication left the minimum is positive, so both new rows are rejected. For existential right ask for the supplied instance. A smaller value invokes the challenge operation, and any other value preserves rejection. For existential left substitute the stored witness for the eigenvariable and shift the old substitution accordingly. This gives exactly the rejected premise. These are recursive calls on the selected source proof.

[expand](GLforall/Expand.lean) begins with $G=H$ and the unrestricted condition. Load the formulas in $H$ and scan its totals. If all rows are rejected, use the simulation. Otherwise focus on a winning row and retain the original in the context. For implication right both children win. For implication left decide which of the two new rows wins. For existential right use the stored witness. For existential left use a [fresh variable](GLforall/Focus.lean) computed from the body, remaining row and current context. A smaller instance triggers a restart. Otherwise the new row wins. Each logical step strictly lowers the connective count and preserves the bound $m+c\le M$. At an atomic winner, agreement gives the required guarantee. The initial continuation makes that guarantee a leaf. This finishes the finite tree.

### 5. Turn each leaf into a proof

Keep the ordinary atomic rows at a leaf. For any positive integer $r$ and assignment $0\le w(A)\le r$ with $w(\bot)=r$, round each value to $\lfloor qw(A)/r\rfloor$. For a winning row $x$ the signed error satisfies

$q S_w(x)-r S_v(x)\le m(x)r.$

Since $S_v(x)\le0$ and $nm(x)\le q$, we obtain $nS_w(x)-r\le0$. Thus the approximated rows cover every integer box. [Direct.lean](GLforall/Direct.lean) proves this directly for assignments to formulas.

First scan for a single row whose upper bound is already nonpositive. This bound counts each bottom coefficient exactly and replaces each other coefficient by its positive part. Such a row goes directly to the pairing procedure below. Otherwise [Project.lean](GLforall/Project.lean) eliminates each non-bottom variable $X$. Write a row as $a_i+c_i X$. Keep the upper bound $a_i+\max(c_i,0)r$ and, for $c_i>0>c_j$, the combination $-c_j a_i+c_i a_j$. To prove coverage of the projection, scan the finite projected list. If all totals were positive, [Bounds.lean](GLforall/Bounds.lean) computes the maximum $b/d$ of zero and the lower bounds $-a_i/c_i$ for positive coefficients by cross multiplication. The endpoints give $b<dr$. The pair inequalities and endpoints give $d a_i+c_i b>0$ for nonpositive coefficients, while the other totals are nonnegative. Put $B=1+\max_i |c_i|$, taking the empty maximum as zero. Scale the old coordinates by $Bd$ and set $X=Bb+1$. This lies in the enlarged box and every total $B(d a_i+c_i b)+c_i$ is strictly positive, contradicting coverage. All comparisons use integers.

After the last elimination, scan for a nonpositive constant row. [Lift.lean](GLforall/Lift.lean) traces projected rows back by finite searches. Each endpoint contributes one original row and each pair contributes the two rows with the indicated positive multiplicities. This yields a nonempty multiset whose flattened row has nonpositive total at every Boolean vertex with bottom one. [Pairing.lean](GLforall/Pairing.lean) pairs each positive occurrence with its negative copy if available. Otherwise a negative bottom must occur, as witnessed by setting only that formula and bottom to one. Removing this pair preserves validity because raising the unmatched formula to one cannot decrease the remaining sum. Identity, bottom, left weakening and mix prove the flattened row. Split, contract, permute and weaken to obtain the required context.

### 6. Reconstruct the original logical steps

[Rules.lean](GLforall/Rules.lean) works with proof objects carrying finitarity certificates. To divide a row of $n>0$ identical copies, split and contract. To interpolate $i$ copies of a block between the zero and $n$ cases, mix $i$ copies of the full premise and $n-i$ copies of the empty-block premise and divide by $n$. This supplies all intermediate premises for repeated implication right. Implication left and existential right apply the ordinary rules one copy at a time with exchange and contraction.

With one body copy, existential left applies directly after renaming. With multiple copies, existential left needs distinct eigenvariable uses. First rename the fresh variable to zero and shift the old context. With $k+1$ body copies, take two substitutions of the premise, one shifting all variables and one fixing zero while shifting the others. Their contexts agree. Mix $k$ copies of the first derivation with one of the second, then divide by $k+1$. This gives one body with the new eigenvariable and $k$ shifted bodies. Apply existential left once and recurse on $k$. The zero case substitutes away the unused parameter. Finally, undo each focus permutation and contract the retained duplicate. [compile](GLforall/Direct.lean) folds these operations over the tree. The result has type Good, so finitarity is verified for the returned tree itself.

## Earlier classical proof for comparison

### 1. Specialize the supplied derivation

Fix $n\ge1$. Let $m(x)$ count occurrences in a row and let $c(x)$ count all implication and existential connectives, with repetitions. Set

$$M=\max_{x\in H}(m(x)+c(x)),\qquad q=\max(1,nM),$$

with maximum zero for an empty list. More generally the code computes mass by summing absolute coefficients, which equals $m(x)$ for ordinary rows. Each implication decomposition adds at most one occurrence and removes at least one connective. Substitution of terms leaves connective counts unchanged. Thus every descendant relevant to the argument has mass at most $M$.

On the grid $0,\ldots,q$, zero is true, bottom has value $q$, implication is truncated subtraction, and an existential is the minimum over the nonempty domain. The minimum is attained since the image lies in a finite chain. The value of an approximated row is $kS(x)-q$ at multiplicity $k$.

Recursively keep just premise $q+1$ at every approximation node of $\pi$. The function GL.specialize preserves all other constructors. For integers $d$,

$$(q+1)d-q\le0\quad\Longleftrightarrow\quad d\le0.$$

The strict gap at $d=1$ explains why premise $q$ is insufficient. GL.finite_sound proves by induction that the selected tree succeeds in every grid model. The selected tree can still contain cancellation. We use its soundness only at the end.

### 2. Atomic certificates over all positive integer grids

For a finite family $J$ of ordinary atomic rows, assume that for every positive integer $r$ and every assignment of integers from $0$ to $r$, with bottom fixed at $r$, at least one row has nonpositive total. We prove that $J$ has a finitary proof.

First construct a nonempty multiset of rows drawn from $J$ whose concatenation is nonpositive under every Boolean assignment with bottom one. [Projection.lean](GLforall/Projection.lean) and [Fourier.lean](GLforall/Fourier.lean) eliminate variables one at a time. Write a row as $a_i+c_i t$ in the variable to eliminate, where $0\le t\le r$. A counterexample makes every row strictly positive. Retain the following projected rows.

* For each row retain $a_i+\max(c_i,0)r$, its maximum at an endpoint.
* For every $c_i>0$ and $c_j<0$ retain $(-c_j)a_i+c_i a_j$.

If all projected rows were strictly positive, every lower bound $-a_i/c_i$ from a positive slope would be strictly below every upper bound $a_j/(-c_j)$ from a negative slope. The endpoint tests allow zero and $r$ to be included as additional lower and upper bounds. Zero-slope rows are already strictly positive. Take the midpoint between the maximum lower and minimum upper bounds. [Interval.lean](GLforall/Interval.lean) clears its denominator, scaling all old indices and $r$ by the same positive integer. This would produce a counterexample to the input family. Hence projection preserves the assumed validity.

With only bottom left, take any successful row at denominator one. Lift this certificate back through projection. Each endpoint row dominates its original row on Boolean assignments. Each paired row equals the sum of the corresponding positive numbers of copies of its original rows because the eliminated coefficients cancel. Lifting a nonempty multiset therefore gives a nonempty multiset at the preceding stage. This proves GL.Atomic.certificate_exists.

For the resulting single aggregate sequent, remove matching opposite occurrences and recover them later by identity and mix. If a positive occurrence $A$ has no negative mate, assign one to $A$ and bottom and zero elsewhere. Validity forces a negative bottom. Remove this pair. The remainder is valid since raising $A$ to one cannot lower its sum and the removed pair then contributes zero. Reinsert the pair using the bottom axiom and mix. A row with no positive entries follows by left weakening from the empty sequent. The induction is on row length. Finally split the aggregate, contract duplicate components, and add any unused components by external weakening. [AtomicRow.lean](GLforall/AtomicRow.lean) and GL.Atomic.completeness verify the entire argument.

### 3. Scaled logical rules

Write $P_n(G)$ for finitary derivability of the componentwise $n$th approximation of $G$. The next rules allow us to reason backwards about failures of $P_n$.

[Scaled.lean](GLforall/Scaled.lean) proves multiplication by repeated mix and division by positive integers by split and external contraction. For implication right the two endpoint premises give all intermediate multiplicities $0\le i\le n$. Mix $i$ copies of the full endpoint with $n-i$ copies of the empty endpoint, then divide by $n$. Applying ordinary implication right between adjacent multiplicities and iterating gives $n$ copies of the implication. For implication left use external weakening to supply the side component for each ordinary introduction. Extend the other branch by left weakening and contract the resulting identical components. Existential right repeats the ordinary rule with the same term.

For existential left, the repeated eigenparameter cannot be discharged one occurrence at a time while it still occurs elsewhere. [Eigen.lean](GLforall/Eigen.lean) proves substitution admissibility for finitary proofs and a separate averaging lemma. From $j+1$ copies at one parameter, form two renamed proofs at distinct fresh indices. Mix $j$ copies of the first proof with one of the second, and divide by $j+1$. This gives $j$ instances of the first parameter and one of the second. Introduce the existential for the single fresh occurrence. Induct on the remaining $j$ occurrences with that existential in the context. GL.CF.scaled_exL is the resulting scaled rule.

### 4. Saturate a failed approximant

Assume for contradiction that $P_n(H)$ fails. Call a finite hypersequent bad when its $n$th approximant lacks a finitary proof. Build an increasing chain of bad finite hypersequents starting at $H$. Retain every existing row. For each non-atomic ordinary row choose a fixed compound occurrence and write $y$ for its remaining signed context. For each term scheduled at this stage extend the chain by the following rows.

| Principal occurrence | Rows added to preserve failure |
|---|---|
| Right $A\to B$ | One of $y-A+B$ and $y$ that preserves failure |
| Left $A\to B$ | Both $y-B+A$ and $y$ |
| Right $\exists x A$ | $y+A(t)$ for the scheduled term $t$ |
| Left $\exists x A$ | $y-A(b)$ for a fresh variable $b$ |

Here addition and subtraction denote insertion on the corresponding side. If the required extension could not be made, the scaled rules would prove the parent's approximant in the context of the old rows. Contraction would then prove the old approximant. For a left existential, finite support gives a variable absent from the whole current context and the body. Substitution maps that variable to zero and shifts the old free indices, giving precisely the required eigenvariable premise.

[Fresh.lean](GLforall/Fresh.lean) builds finite batches of terms by bounding variable indices, symbol names, arities and depth. Every term belongs to all sufficiently late batches. At stage $i$, process the finite product of the old rows and batch $i$. [Saturate.lean](GLforall/Saturate.lean) proves that each task remains discharged at subsequent stages. In particular, the principal occurrence is fixed independently of the scheduled term. The construction enumerates terms, never candidate proofs.

### 5. One grid model for all accumulated atomic rows

At a finite stage retain only ordinary atomic rows of mass at most $M$. If their approximants were valid over all positive integer grids, the atomic certificate theorem would prove them, and weakening would contradict badness of the entire stage. Thus some positive denominator $r$ and assignment make all those approximants fail.

Round each atomic index $b$ to $\lfloor bq/r\rfloor$. For a row $x$ the signed error satisfies

$$q S_r(x)-r S_q(x)\le m(x)r.$$

If $S_q(x)\le0$, then $nS_r(x)\le r$ since $nm(x)\le q$. This contradicts failure of its approximant. Hence every finite stage has an assignment on the same grid $q$ making each retained atomic row strictly positive. [Countermodel.lean](GLforall/Countermodel.lean) uses the free term algebra to realize arbitrary assignments to syntactic atoms.

[Diagonal.lean](GLforall/Diagonal.lean) proves the compactness step directly. Call a condition persistent if every finite stage admits an assignment satisfying it. If no value of one coordinate preserved persistence, finitely many obstructing stages would have a maximum, contradicting persistence there. Iterate this argument over the finite coordinates at each stage. The resulting assignments agree on already fixed coordinates. Define a global assignment using any stage containing each coordinate. Agreement makes this well defined for the relevant rows. No external compactness theorem is assumed.

### 6. Refute the original conclusion

Induct on the connective count of a seen ordinary row with $m(x)+c(x)\le M$. The atomic case follows from the global assignment. For implication right the parent total is the maximum of the two child totals, and one selected child is strictly positive. For implication left the parent total is the minimum, and both children are strictly positive. For existential right choose a minimizing term from the term domain. Saturation scheduled this very term. For existential left the minimum is at most the value at the fresh parameter, so subtracting the minimum preserves strict positivity. All recursive calls have strictly fewer connectives and stay within the original budget.

Thus every initial component fails in one grid model. GL.Saturation.countermodel records this implication. But GL.finite_sound applied to GL.specialize of the supplied proof forces some component to succeed in exactly that model. This contradiction proves GL.classical_approximate_elimination in [ClassicalRoute.lean](GLforall/ClassicalRoute.lean). Finally choose the finitary premises for $n=1,2,\ldots$ and apply the approximation constructor once.

## Scope of the older proofs

The earlier saturation argument establishes existence by contradiction. Its use of the input proof is explicit at specialization and grid soundness. The subsequent selection of a finite derivation is noncomputable. It does not provide an effective inductive transformation of the selected proof into a GŁ∀ tree.

The [separate LK route](LK-and-witnesses.md) verifies classical compilation, LK cut elimination, finite Herbrand tuples, simultaneous success, and cut-free atomic leaf proofs. It also gives reconstruction for positive and stratified fragments. General labelled reconstruction along the supplied Skolem route and executable proof extraction via that LK route remain separate questions. Neither is used as an assumption of GL.cut_elimination.
