# Classical compilation and Herbrand witnesses

This document describes the separate LK route through the project. The unrestricted theorem in [README.md](README.md) uses saturation. The LK route provides the stronger information about witnesses stated here and gives automatic reconstruction for the positive fragment.

## Main result

Given a derivation $\pi$ of $H$, a route from $[H]$ to an atomic frontier $F$ introducing $k$ new variables, and $n>0$, there is a nonempty finite list $U$ of tuples of $k$ terms. For **every** positive integer $r$, nonempty domain, interpretation with values in $\{0,\ldots,r\}$, and assignment, there is **one** $u\in U$ such that

$\forall G\in F\ \exists x\in G,\quad n S_r(x[u])-r\le 0.$

Here $S_r$ is the signed component sum in integer units. The same tuple works for every leaf, although the successful component can differ from leaf to leaf. The list is independent of the target denominator and model. This order of quantifiers is essential. The formal statement is at the end of [Rounding.lean](GLforall/Rounding.lean).

## Finite-grid theorem

Let $H$ have a well-founded derivation $\pi$ in the calculus below, possibly using cancellation and infinitary approximation. For every $q\ge1$, every nonempty domain, every interpretation of the functions and of the marked predicates, and every assignment, the classical formula $\mathrm{hyper}(q,H)$ holds. In fact the formal argument also works for the one-point grid $q=0$.

The proof produces a finite derivation of $H$ in an auxiliary calculus with cancellation and a single-premise grid rule. Its type is `GL.specialize : {H : Hyper} → Proof H → (q : Nat) → FiniteProof q H`. Its semantic consequence is GL.translated_sound. GL.LK.compile then constructs an LK proof of the translation.

The reference is [Jin Wei, Approximate Completeness of Hypersequent Calculus for First-Order Łukasiewicz Logic](https://arxiv.org/pdf/2412.04843), especially Definitions 2.7, 2.8 and 2.11–2.13 in the PDF consulted. Here a component is a list of signed occurrences. Left occurrences have coefficient $-1$ and right occurrences $+1$. The row language also permits general integer coefficients. Lists have explicit exchange rules. Function and predicate symbols are indexed by arity and a natural number.

## Proof

### 1. Threshold formulas

Write $V(A)\in\{0,\ldots,q\}$, with zero true. Interpret bottom by $q$, implication by truncated subtraction $V(B)\mathbin{\dot-}V(A)$, and an existential by the minimum over its instances. The image of the nonempty domain is a nonempty finite set of indices, even when the domain is infinite. It has a least element, attained by some instance. GL.leastExists proves this by induction on a natural upper bound. GL.min_spec gives both attainment and the lower-bound property.

Replace each predicate by marked predicates of the same arity. Decode a tuple by taking the least index marked there, adjoining $q$ unconditionally. Marking exactly the original value recovers any grid interpretation (GL.decode_encode). No consistency conditions on marks are assumed.

For every integer $i$ we prove $T_i(A)\leftrightarrow V(A)\le i$ by structural induction. The outside cases are false below zero and true from $q$ onwards. For $0\le i<q$ the cases are as follows.

* An atom translates to the disjunction of its marks through $i$. The default index cannot contribute below $q$, so the least-index property proves the claim. Bottom translates to false.
* For implication take the conjunction, for $0\le j\le q$, of $T_j(A)\to T_{j+i}(B)$. Taking $j=V(A)$ yields $V(B)\le V(A)+i$. Conversely this inequality gives $V(B)\le j+i$ whenever $V(A)\le j$. This is precisely the required truncated-subtraction bound.
* For an existential take $\exists x\,T_i(A)$. Attainment of the minimum proves the forward direction from the value bound. Every witness bounds the minimum from above, giving the converse.

This proves GL.correct and GL.threshold_correct. Monotonicity follows by transitivity (GL.monotone). The finite conjunctions and disjunctions are explicit syntax indexed by finite types. The atom clause pads unused positions with false.

Under a binder, lift a simultaneous substitution by fixing index zero and incrementing all free indices of each replacement term. Induction on terms gives GL.eval_sub. Evaluating a lifted substitution in an extended assignment gives the extended substituted assignment (GL.lift_eval). Induction on formulas now proves GL.tr_sub as a syntactic equality and GL.holds_sub as an equivalence. Encoding a grid model and comparing all thresholds gives GL.value_sub. Bound-variable renaming is implicit in de Bruijn syntax.

### 2. Components and cancellation

For a row $X$ put $S(X)=\sum_{(A,c)\in X}cV(A)$. The exact-value test $E_j(A)=T_j(A)\land\neg T_{j-1}(A)$ holds for exactly one $j$, including at zero. Starting with an accumulator $d$, translate the empty row as the Boolean constant for $d\le0$. Skip zero coefficients. For a head $(A,c)$ and tail $Y$ take

$$\bigwedge_{j=0}^q (E_j(A)\to \mathrm{test}(Y,d+cj)).$$

Only $j=V(A)$ imposes a condition. Induction on the tail proves equivalence to $d+S(X)\le0$ (GL.test_correct). Disjoining the tests with initial accumulator zero proves GL.hyper_correct. An empty hypersequent is false.

Fix a duplicate-free list of formulas covering the row. For each basis formula $A$, evaluate the row on the indicator of $A$ to obtain its net coefficient. Peeling off each basis element partitions the sum into its contribution and the remaining restricted sum. Coverage removes the restriction (GL.collect_correct). Inserting the same formula on both sides changes each indicator sum by zero. Thus with **the same basis** the two collected tests are equal as syntax (GL.cancel_syntax). This applies to repeated quantified formulas. GL.basisOf supplies a covering order for a row. A shared order can be obtained from the concatenation of the rows under consideration.

Different orders and substitutions that identify formulas need not give literal equality. GL.recollect_sub proves semantic equivalence by evaluating both sides in the substituted assignment. The main hypersequent translation uses raw rows. The optional collection operation uses classical equality on formulas and is noncomputable. The raw threshold and row translations are executable.

### 3. Finite specialization and soundness

At each approximation node keep only the premise for $q+1$ and recursively specialize it. Preserve all other constructors, recursively treating every premise. This is structural recursion on the supplied tree, relative to its premise functions. All resulting nodes are finitely branching and the resulting inductive tree is well founded. Thus it is finite. GL.specialize implements the recursion.

For a component of difference $d$, approximation with multiplicity $k$ has difference $kd-q$ by additivity of replication and the extra left bottom (GL.apx_total). If $d\le0$ this is nonpositive. If $d>0$, integrality gives $d\ge1$, so $(q+1)d-q\ge1$. Consequently the selected premise is equivalent componentwise to the conclusion, hence also after external disjunction (GL.selector and GL.hyper_apx). Taking $k=q$ would admit $d=1$.

Induct on the specialized proof for every assignment. When a shared external context succeeds, the conclusion already succeeds. Otherwise use the following local calculations.

* Identity and the empty sequent have difference zero. Bottom on the left bounds every single right formula. Exchange preserves sums or disjunctions. External weakening and contraction preserve success. Left weakening subtracts a nonnegative value.
* Mix adds two nonpositive differences. For split, a nonpositive sum has at least one nonpositive summand. Cancellation subtracts and adds the same value.
* With $a=V(A),b=V(B)$, right implication gives $\max(d,d+b-a)$, so both premises suffice. Left implication gives $\min(d,d+a-b)$, so either component suffices.
* On the right, the existential minimum is at most the value of the supplied term instance. On the left, extend the assignment by a minimizing witness. Shifting every old free index preserves the old context under this extension. The premise therefore gives exactly the desired inequality or a successful old context.
* The selected approximation rule was justified above.

This proves GL.finite_sound. Decode the marks and apply GL.hyper_correct to obtain GL.translated_sound.

### 4. Witness benchmark

Let $p_i=P(f^i(c))$ on the grid. If every one of the first $n>0$ truncated increments satisfied $n(p_{i+1}\mathbin{\dot-}p_i)>q$, each would be positive. Summing gives $n(p_n-p_0)\ge n(q+1)$, contradicting $0\le p_0,p_n\le q$. GL.benchmark proves the resulting existence of an index $i<n$ by induction on prefix length. This verifies the numerical estimate for the proposed candidates. It does not extract terms from a normalized proof.

### 5. Compiling to classical sequents

[LK.lean](GLforall/LK.lean) defines multi-succedent classical sequents as an indexed type. A proof is a tree of constructors. Context inclusion combines exchange, contraction and weakening. Finite conjunction and disjunction have indexed rules. Existential left shifts both contexts before opening the body at index zero.

For a finite propositional consequence, collect the marked atoms and opaque existential formulas in its premises and conclusion. Cut successively on these formulas. At a terminal branch regard an atom as true exactly when it occurs on the left. Every collected atom absent on the left occurs on the right. Induction on each formula derives its insertion on the right when true and on the left when false. If some premise is false, contract the duplicate left occurrence. Otherwise the conclusion is true and the analogous right contraction closes the branch. This is the proof of LK.reflect. It uses no first-order completeness assumption.

A certificate in [Certificate.lean](GLforall/Certificate.lean) records finitely many formulas, their LK proofs and a propositional consequence. Joining two certificates concatenates the facts. Discharging the list by cuts gives an LK proof. The intermediate predicates on valuations serve to verify the finite propositional argument.

For each formula needed locally, derive threshold monotonicity in LK. The existential case uses both quantifier rules and the identity obtained by opening a shifted binder at the new variable. For a propositional valuation satisfying these finitely many facts, take the least true threshold. It exists since the endpoint is true. Every threshold is then equivalent to comparison with this index. The row argument of §2 works for these indices. The implication equation follows by choosing the antecedent index in the translated conjunction. For existential right an explicit instance of the LK right rule gives the required bound.

For existential left split on the exact index $j$ of the existential. From its upper threshold derive $\exists x\,T_j(A)$. At $j=q$ introduce a dummy witness for truth. Open this existential with the LK left rule and shift the entire old context. The body index is at most $j$. Replacing that body on the left by the existential of index $j$ can only decrease the signed sum. Reclose the branch and combine all indices. [Compiler.lean](GLforall/Compiler.lean) implements the induction, including cancellation, approximation and both directions of the recollection equivalence. [LKSound.lean](GLforall/LKSound.lean) checks every classical rule independently.

### 6. Synchronizing a supplied frontier

The frontier represents a conjunction of hypersequents. An ordinary level can keep a node, rearrange occurrences, expand right implication into two nodes, expand left implication into a bar, or replace a left existential by a specified term. In each case the child conditions follow from the parent using the signed equations. A left instance has index at least the existential minimum, so subtracting it preserves success.

At a witness level all active nodes have the same right existential body $A$. Inactive nodes are shifted. Split once on the exact index $j$ of $\exists x A$, then open one witness for $T_j(A)$. Its index is at most $j$ and therefore works in every active component. The induction in LK.levelCert uses this single inequality for the entire frontier. Introduce the new existential **outside** the child conjunction. LK.sharedStep proves the resulting implication. Compose ordinary steps by implication transitivity and lift the remaining route under each new existential with LK.existMono. This proves LK.synchronize and, with the compiler, LK.frontierProof. Atomicity gives a quantifier-free matrix by induction on its rows.

The route is supplied as typed data. Its ordinary left-existential steps accept arbitrary terms, which is sufficient for the forward implication. It does not enforce the positional labels, Skolem freshness or dependency conventions needed for reverse reconstruction in [Wei, Definition 4.1 and §4](https://arxiv.org/pdf/2412.04843). [LKChecks.lean](GLforall/LKChecks.lean) exhibits a branching route with four atomic leaves and one shared witness.

### 7. Cut elimination for LK

The proof in [World.lean](GLforall/World.lean), [Reflection.lean](GLforall/Reflection.lean) and [NormalizeLK.lean](GLforall/NormalizeLK.lean) is a normalization argument by interpretation. A world is a pair of finite contexts. It is solved if its sequent has a cut-free LK derivation. An extension applies one substitution to both contexts and permits additional formulas. Substitution composition proves transitivity.

Interpret a formula positively at a world and substitution. Its negative interpretation requires that every extension with a positive realization solves that extension. Atomic positive realization is left membership. Truth is automatic and falsity requires every extension to be solved. A positive implication solves any extension with a positive antecedent and negative consequent. A positive conjunction solves an extension with any one negative conjunct. A positive disjunction requires all disjuncts negative. A positive existential accepts a continuation that solves every further extension given any term and a positive realization of the corresponding body. Allowing the further extension before selecting the term is crucial for the eigenvariable case.

Two inductions finish the proof.

1. By formula induction, left membership gives a positive realization and right membership a negative one. For example, to realize a left implication, extend the right context by its antecedent and the left context separately by its consequent. Reflection for the smaller formulas supplies both cut-free premises. Apply implication left and contract the repeated principal formula. For a left existential shift both contexts first and then choose variable zero. The resulting body substitution is exactly the lifted one.
2. By induction on an arbitrary LK derivation, if every antecedent is positive and every succedent negative, the world is solved. In the cut case the second premise supplies the negative interpretation of the cut formula in every extension. Pass this to the first premise. No cut constructor is needed in the resulting witness.

Use the end sequent itself as the world and the identity substitution. Reflection supplies all hypotheses. Thus for every $d:\mathrm{LK}(\Gamma,\Delta)$ there exists a cut-free $p:\mathrm{LK}(\Gamma,\Delta)$. LK.normalize selects such a proof by classical choice. This theorem concerns the classical calculus only.

### 8. Herbrand expansion

Collect the terms at existential-right nodes in a cut-free proof of the existential closure of a quantifier-free matrix. Keep repetitions. For a prefix of length $k$, take the Cartesian power of this finite list, with the empty tuple for $k=0$. This deliberately includes combinations that need not occur along a single proof branch.

For any propositional valuation, call a formula successful if a sequence of available instantiations reaches a true quantifier-free formula. Induct on the cut-free proof with quantifier-free antecedents and existential-prefixed succedents. A branch with all antecedents true and no successful succedent is impossible. Existential left is excluded by the antecedent invariant. Existential right adds its own term to the available list. The connective rules follow by propositional evaluation. Thus some complete tuple succeeds under every valuation. LK.extract constructs an LK proof of the expanded succedent via finite propositional reflection. This expansion proof may itself use cuts.

LK.open_assign identifies the successive openings with a simultaneous substitution. Soundness of the expansion and the conjunction translation now give LK.simultaneous. [ExtractionChecks.lean](GLforall/ExtractionChecks.lean) checks two nested binders and their term order. The procedure does not minimize tuples or ground all remaining parameters.

### 9. Rounding

Let $M$ be the maximum sum of absolute coefficients in any leaf component and set $q=\max(1,nM)$. For denominator $r>0$ send each atomic index $b$ to $\lfloor bq/r\rfloor$ without changing the domain, functions or assignment. Bottom maps exactly. Each atom has scaled error between zero and $r$, so the signed row error satisfies

$q S_r(x)-r S_q(x)\le \mathrm{mass}(x)r.$

For a successful grid component, $S_q(x)\le0$. Multiply by $n$ and use $n\,\mathrm{mass}(x)\le q$ to conclude $nS_r(x)\le r$. Term substitution preserves atomicity and mass. Applying this argument to the tuple from LK.simultaneous proves GL.approximate_witnesses.

**Mathematical extension beyond the Lean statement.** For real atomic values $b\in[0,1]$ use $\lfloor qb\rfloor$ directly. Each normalized atomic error is at most $1/q$. The signed error is bounded by $M/q\le1/n$. The same tuple therefore works for every leaf. For any choice of one leaf per tuple, the successful tuple works for its chosen leaf, proving validity of the joined approximated instances. This real-valued argument has not been formalized in this Std-only project.

## From witnesses to derivations

[Selections.lean](GLforall/Selections.lean) works in the free term algebra. The domain consists of terms, functions build syntax and the assignment maps each variable to itself. For any assignment of grid values to syntactic atoms this model realizes those exact values. A selection chooses one leaf per tuple occurrence, allowing independent choices even for duplicate tuples. The simultaneous successful tuple guarantees a successful row in the combined selection. The integer certificate argument in [Fourier.lean](GLforall/Fourier.lean) gives a finite cut-free proof for each selection. This is GL.Atomic.leaf_proofs.

[Backwards.lean](GLforall/Backwards.lean) and [Reconstruct.lean](GLforall/Reconstruct.lean) reverse levels without a left existential. Fix all other choices as the shared external context. On a branching level the two available selections supply the two premises of scaled implication right. At a witness level the last term is removed from the tuple after existential introduction. The proof proceeds one tuple at a time. At the root all remaining tuples are empty and contraction removes duplicate rows.

[Positive.lean](GLforall/Positive.lean) verifies automatic decomposition when all existential occurrences have positive signed polarity. Row complexity counts connectives. The cost of a hypersequent is the sum of three raised to each row complexity. The cost of a frontier is the sum of three raised to each hypersequent cost. Either implication decomposition strictly lowers frontier cost, even when it produces two children. External rearrangement preserves cost. The witness step shifts all other nodes and also lowers cost. [Stratified.lean](GLforall/Stratified.lean) first inverts implication and left existential steps to extend the theorem to paths with negative existentials before positive ones.

The supplied-route theorem permits arbitrary left instance terms in the forward direction. A general reverse construction along that same route would still require a suitable dependency order and elimination of Skolem terms. No such general reverse-route theorem is claimed here.
