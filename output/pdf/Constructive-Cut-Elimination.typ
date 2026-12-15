#set document(title: "Constructive approximate cut elimination for first-order Łukasiewicz hypersequents")
#let ink = rgb("#172637")
#let teal = rgb("#08635e")
#let muted = rgb("#475e70")
#let sans = "Calibri"
#let label(body) = text(font: sans, size: 9pt, weight: "bold", fill: teal, tracking: 0.6pt, body)
#set page(paper: "a4", margin: (x: 24mm, top: 24mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 {
    set text(font: sans, size: 9pt, fill: muted)
    [Constructive approximate cut elimination #h(1fr) GŁ∀ #h(5pt) / #h(5pt) Lean 4]
    v(4pt)
    line(length: 100%, stroke: 0.5pt + rgb("#b9ccce"))
  },
  footer: context {
    line(length: 100%, stroke: 0.5pt + rgb("#b9ccce"))
    v(4pt)
    set text(font: sans, size: 9pt, fill: muted)
    [First-order Łukasiewicz logic #h(1fr) #counter(page).display("1") #h(3pt) / #h(3pt) #counter(page).final().first()]
  })
#set text(font: "Libertinus Serif", size: 11.9pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.64em, spacing: 0.89em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 13pt, below: 12pt)[#text(font: sans, size: 19pt, weight: "bold", fill: ink)[#text(fill: teal)[#counter(heading).display()] #h(4pt) #it.body]]
#show heading.where(level: 2): it => block(above: 12pt, below: 5pt)[#text(font: sans, size: 13pt, weight: "bold", fill: teal)[#it.body]]
#show raw: set text(font: "DejaVu Sans Mono", size: 8.8pt)
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#let claim(tag,body) = block(width: 100%, inset: (x: 12pt, y: 9pt), above: 10pt, below: 10pt, fill: rgb("#edf5f3"), stroke: (left: 2pt + teal))[
  #text(weight: "bold", fill: teal)[#tag] #body]
#let algo(body) = block(width: 100%, fill: rgb("#f2f5f8"), inset: 10pt, above: 8pt, below: 9pt)[#set par(justify: false, leading: 5pt)
#body]
#let endproof = box(stroke: 0.65pt + teal, width: 6pt, height: 6pt)
#let rowtable(..args) = {
 set text(size: 11pt)
 set par(justify: false, leading: 4pt)
 table(columns: (27%,73%), inset: (x: 6pt, y: 5pt), stroke: (x: none, y: 0.45pt + rgb("#b9ccce")), ..args)
}

#label[PROOF THEORY   /   RESEARCH PAPER]
#v(13pt)
#text(font: sans, size: 27pt, weight: "bold")[Constructive approximate cut elimination for first-order Łukasiewicz hypersequents]
#v(6pt)
#text(size: 14pt, fill: teal)[A proof transformation by finite grids and revisable witnesses]
#v(13pt)
#line(length: 100%, stroke: 1pt + teal)
#v(5pt)

*Abstract.* Given a well-founded GŁ∀ derivation with cancellation and infinitary approximation, we compute a finite derivation of each positive approximation of its conclusion. The computed derivation contains neither of the two additional rules. The main difficulty is to handle an existential formula when its best instance may lie anywhere in an infinite term domain. We use a tentative witness together with an operation that restarts the pending computation at a strictly smaller grid index. A continuation combines the resulting cases while retaining the rows already obtained. At atomic leaves an integer projection algorithm produces multiplicities from which we build a derivation. The construction is formalized in Lean 4 and applies to open hypersequents with unrestricted quantifier nesting.

= Introduction

A proof of an existential sequent may contain the term needed to justify it, yet that term need not be visible in the conclusion. Consider $P(b) ⇒ exists x P(x)$. Starting with a parameter $a$ seems harmless until an assignment gives $P(a)$ a larger value than $P(b)$. With truth represented by zero, this makes the sequent appear to fail. The source proof tells us where to look next. Its existential-right inference can supply $b$, and the strictly smaller value pays for trying again.

This suggests a way to avoid searching through all terms. We let the proof challenge guesses made during decomposition of its own conclusion. The challenge mechanism works under further substitutions, so nested quantifiers require no prenex conversion.

#claim[Main theorem.][For every proof $π$ of an ordinary hypersequent $H$ in GŁ∀ extended by cancellation and approximation, and every integer $n ≥ 1$, the algorithm $E(π,n)$ returns a finitary GŁ∀ proof of $H_(1/n)$. Applying approximation once to this family yields a proof of $H$ whose only infinitary inference is at the root.]

Baaz and Metcalfe \[1\] developed the hypersequent approach and an approximate Herbrand theorem. Wei \[2\] treats approximate completeness for arbitrary first-order formulas. Our starting datum is a derivation. We give an algorithm on that datum, prove its invariants, and describe exactly what the executable Lean theorem certifies.

#pagebreak()
= The calculus and the precision parameter

Terms are built from variables and finite-arity function symbols. Formulas use predicates, $⊥$, $→$, and $exists$. Write a sequent as a *row* $x$, a finite list of signed occurrences. We write $-A$ for a left occurrence and $+A$ for a right occurrence. These signs denote positions, not connectives. Juxtaposition concatenates rows, and $k x$ repeats a row $k$ times. A hypersequent is a finite list of rows separated by $∣$. Its rows are alternatives. A row is ordinary when every coefficient is $-1$ or $1$.

For an assignment $v$ to formulas write $S_v(x)=sum_((A,c) in x) c v(A)$. A row wins when $S_v(x) ≤ 0$. A hypersequent wins if some row wins. At grid size $q$ we use $0,…,q$, with $v(⊥)=q$ and $v(A → B)=max(v(B)-v(A),0)$. Section 4 gives the operational treatment of $exists$.

== Finitary rules

The initial rows are $-A,+A$, the empty row, and $-⊥,+A$. The calculus permits exchange within and between rows, external weakening and contraction, and left weakening. Mix combines $x ∣ G$ and $y ∣ G$ into $x y ∣ G$. Split takes $x y ∣ G$ to $x ∣ y ∣ G$. In the table, a comma separates occurrences, and each premise and conclusion carries the same additional hypersequent $G$. A fresh eigenvariable $a$ is absent from the conclusion.

#rowtable(
  [*Conclusion*], [*Required premises*],
  [$+(A → B),x$], [$-A,+B,x$ and $x$, in two separate premises],
  [$-(A → B),x$], [$-B,+A,x ∣ x$, in a single premise],
  [$+(exists z B),x$], [$+B[t \/ z],x$ for a term $t$],
  [$-(exists z B),x$], [$-B[a \/ z],x$ with $a$ fresh for the entire context],
)

== Two additional input rules

Cancellation deletes $-A,+A$ from a row. This suffices to express cut. Given $+A,x ∣ G$ and $-A,y ∣ G$, mix the two rows, exchange the occurrences of $A$ to the front, and cancel them to obtain $x y ∣ G$. If the side contexts differ, first weaken both premises to their union. Consequently any such cuts in a source proof can be expanded before running the algorithm.

Define $x_(1/n)= -⊥,n x$ and apply this operation to every row of $H$ to form $H_(1/n)$. The approximation rule infers $H$ from the family $(H_(1/k))_(k ≥ 1)$. Fix the requested $n$. With $m(x)=sum |c|$ over all occurrences and $l(x)$ the number of logical connectives in $x$, set
$ M=max_(x in H) (m(x)+l(x)), quad q=max(1,n M). $
The empty maximum is zero. Each implication expansion adds at most one occurrence and removes at least one connective. Opening an existential preserves the occurrence count and removes one connective. Thus every descendant has mass at most $M$.

At each input approximation keep the premise of multiplicity $q+1$. If $d$ is a positive integral row total, then $(q+1)d-q ≥ 1$. Multiplicity $q$ would fail at $d=1$. The selected proof retains each approximation marker with one child. Well-founded recursion on the input produces a finite tree for this fixed grid.

#pagebreak()
= How a case split becomes a single proof

The algorithm will inspect possible values of atoms. The calculus has no rule allowing a proof for each of $q+1$ possible values to be placed above a common conclusion. We therefore specify what each case must contribute to a proof under construction.

== Expansion trees

Write $T(G)$ for the type of finite expansion trees rooted at $G$, with $n,q$ fixed. The four logical steps follow the table in Section 2, read from conclusion to premises. A *focus* step picks $x in G$, permutes it into a row $y$ with the selected occurrence first, and continues at $y ∣ G$. Keeping $x$ available will let other cases use it again. An existential-left node records a fresh parameter and a substitution witnessing its freshness.

An atomic assignment $v$ gives each syntactic atom a grid index, with bottom fixed at $q$. Write $"Hit"(J,v)$ if some ordinary atomic row $x in J$ satisfies $n m(x) ≤ q$ and $S_v(x) ≤ 0$. A leaf of $T(J)$ must supply
$ forall v thin exists x in J quad x " is ordinary and atomic", quad n m(x) ≤ q, quad S_v(x) ≤ 0. $
The quantifier order matters. For the two rows $P ⇒ Q$ and $Q ⇒ P$, every assignment has a winner, but neither row wins for all assignments. Also, a leaf may still contain compound rows. Only its atomic winners will be used to close it.

== Worlds and continuations

A world $w=(G,P)$ consists of available rows and a condition on assignments. An extension adds rows and strengthens the condition. Write $G subset.eq K$ for membership inclusion, ignoring multiplicities of whole rows. Finitary weakening and contraction justify this convention. Multiplicities *inside* a row are always preserved.

Let $C(P,J)$ abbreviate $forall v, P(v) ⇒ "Hit"(J,v)$. A solution at $w$ accepts any larger context $K$ and a function $k$ that can finish a tree upon receiving a sufficiently covered context. Its type is
$ "Solve"(G,P) = product_(K supset.eq G) ((product_(J supset.eq K) (C(P,J) → T(J))) → T(K)). $
Here a product means a function with the indicated dependent arguments. Calling $k$ is how a branch passes its work to the rest of the computation.

#claim[Lemma 1.][For a decidable test $D(v)$, solutions for $(G,P and D)$ and $(G,P and not D)$ compute a solution for $(G,P)$.]

*Proof.* Run the first solution at $K$. Whenever it supplies $J supset.eq K$ with coverage for $P and D$, run the second at $J$. When the second supplies $L supset.eq J$, the first coverage persists because $J subset.eq L$. For an assignment satisfying $P$, decide $D$ and use the corresponding coverage. This yields a proof $h$ of $C(P,L)$, so return $k(L,h)$. Both calls return ordinary expansion trees. #endproof

Iterating the lemma over the possible values of an atom gives finite case analysis. An impossible condition closes by vacuous coverage. No decision procedure for the condition $P$ itself is required.

#pagebreak()
= Revisable existential witnesses

A finite range does not turn a search over all terms into a finite computation. Even deciding whether any instance has value zero could demand an unbounded search. The algorithm only needs to respond to the instances that arise as the proof proceeds.

== Evidence for an index

Write $R_w(A,i)$ for the data supporting index $i$ for formula $A$ in world $w$. Evidence is preserved in every extension $u ≽ w$. For atoms this follows by strengthening the assignment condition. For the other clauses it follows recursively.

#rowtable(
  [*Formula*],[*Evidence stored at index $i$*],
  [$P(t)$],[Every assignment satisfying the condition gives $P(t)$ index $i$.],
  [$⊥$],[The equality $i=q$.],
  [$B → C$],[Indices $j,k$, evidence for $B,j$ and $C,k$, and $i=max(k-j,0)$.],
  [$exists z B$],[A term $t$ with $R_w(B[t],i)$, together with a function taking any $u ≽ w$, term $s$, index $j<i$ and $R_u(B[s],j)$ to a solution at $u$.],
)

In the last clause $B[t]$ denotes capture-free instantiation. The function is a response to a *challenge*. It need not show that no smaller value exists. Its result solves the current proof obligation if a smaller instance is actually exhibited.

#claim[Lemma 2 (coverage).][Given a formula $A$ and a continuation $k$ that produces a solution at any extension $u$ from $i$ and $R_u(A,i)$, one can compute a solution at $w$.]

*Proof.* Recurse on the number of connectives of $A$. For an atom use Lemma 1. For bottom pass $q$. For implication cover the antecedent and then the consequent, transporting the earlier evidence to the later world. For an existential first cover $B[a]$ for a fixed dummy variable $a$. Given the resulting candidate, perform the following recursion, where the extension proofs are implicit.

#algo[
  *Try*$(w,t,i,e)$, with $e : R_w(B[t],i)$ \
  #h(12pt) Define *challenge*$(u,s,j,e')$ for $u ≽ w$ and $j<i$ by \
  #h(24pt) returning *Try*$(u,s,j,e')$. \
  #h(12pt) Return $k(w,i,((t,e),"challenge"))$.
]

On a restart compose the old extension with the new one. The candidate travels with its own evidence, and the continuation still receives an extension of the world it started in. The recursive call in the challenge has a smaller natural number $j$. The initial call to cover the body is justified by its smaller formula complexity. These are separate well-founded recursions. #endproof

== Why a table can keep its old entries

If two pieces of evidence for the same formula disagree, they compute a solution. Distinct indices for an atom make the condition impossible. For implication some child indices must disagree. For an existential the lower witness challenges the higher candidate. Thus a table can compare indices on insertion and keep its established values, even when a substitution identifies two previously distinct formulas. A restart passes through the saved continuation, so it need never overwrite a settled entry.

#pagebreak()
= Reading the input proof backwards

Let $e$ be a finite table of formulas with their indices and evidence. For a substitution $σ$, a row $x$ is *rejected* if every substituted formula is in the table and
$ S_(e,σ)(x) = sum_((A,c) in x) c thin e(A σ) > 0. $
Write $"Deny"(e,σ,H)$ for rejection of every row. Table extensions preserve rejection because they agree on the old keys. The input proof will be used precisely when the table appears to reject its conclusion.

#claim[Lemma 3 (simulation).][For a specialized proof $p$ of $H$, every world $w$, table $e$ at $w$ and substitution $σ$, evidence of $"Deny"(e,σ,H)$ computes a solution at $w$.]

*Proof.* Induct on the selected proof, keeping the world, table and substitution arbitrary. Asking the table for a missing formula invokes Lemma 2 with the remaining computation as continuation. Consequently any challenge or conflicting entry already has the type of result we need.

*Initial and structural rules.* Identity and the empty row have total zero. A bottom axiom has total at most zero. Hence the assumed rejection of an axiom is impossible. Permutations preserve sums. For external weakening discard the new rejection, and for contraction use it twice. Deleting a left occurrence can only increase the total. For split add the positive totals. For mix a positive sum has a positive summand, which determines the recursive call. In every case the unchanged side context remains rejected.

*Cancellation and approximation.* Ask for the substituted cut formula once. Reinserting it with signs $-1$ and $+1$ changes the total by zero. Recurse on the premise. At an approximation node ask for bottom and apply $(q+1)d-q>0$ to each rejected row. This is the only recursive call at that node.

*Implication.* Let $d$ be the total of the residual row, and $a,b$ the indices of antecedent and consequent obtained from the evidence. The two identities are
$ d + max(b-a,0) &= max(d+b-a,d), \
  d - max(b-a,0) &= min(d+a-b,d). $
A rejected right implication gives a positive argument of the maximum. Recurse on that premise. A rejected left implication gives two positive arguments of the minimum. Both rows occur together in the single premise.

*Existential right.* Let $i$ be the provisional index and $t$ the term in the inference. Ask for the instance at $t σ$. If its value $j$ is smaller than $i$, invoke the challenge. Otherwise $d+j ≥ d+i>0$, so the premise is rejected.

*Existential left.* Retrieve the stored witness $t$ at index $i$. Extend the substitution by mapping the new variable to $t$ and each shifted old variable to its old image. Then the body has the witnessed index, and the shifted residual row and side context have their former totals. The premise is rejected at this new substitution. This is why the induction hypothesis must quantify over substitutions. #endproof

#pagebreak()
= From a winning row to an expansion tree

The previous lemma handles a simultaneous failure. In the complementary case the algorithm finds a winning row in the initial table. It must turn this fact into syntactic steps that remain useful when further cases add rows to the context.

#claim[Lemma 4 (expansion).][Suppose $x$ is an available ordinary row with $m(x)+l(x) ≤ M$. If all its formulas are loaded and its total is nonpositive, one can compute a solution in the current world.]

*Proof.* Induct on $l(x)$. For an atomic row, evidence implies agreement with every assignment satisfying the condition. The mass bound gives $n m(x) ≤ q$. Pass this row to the continuation as a witness to coverage.

Otherwise, bring the first compound occurrence to the front of a copy of $x$ by a focus step. At a right implication both arguments of the maximum in Section 5 are nonpositive. Produce both child trees recursively. At a left implication test the residual total. If it is nonpositive, use that row. Otherwise the other row must win. Keep both in the one premise required by the rule.

For a right existential use the stored witness, preserving the total exactly. For a left existential choose a variable fresh for the body, the residual row and the *current* context. Ask for that instance in the extended context. A smaller value invokes the challenge operation. Otherwise subtracting the new value leaves the row winning. Each recursive descent consumes a connective and stays within the budget. The solution for a child is run with that child context and the inherited continuation. #endproof

== The complete expansion procedure

#algo[
  *Expand*$(π,H,n)$ \
  #h(12pt) Compute $M,q$ and specialize $π$ at grid $q$. \
  #h(12pt) Start with rows $H$, the unrestricted condition and an empty table. \
  #h(12pt) Load the formulas in $H$ using coverage, then scan its rows. \
  #h(24pt) If a row wins, run Lemma 4 on the first such row. \
  #h(24pt) Otherwise run Lemma 3 on the specialized proof at the identity substitution. \
  #h(12pt) Run this solution at $H$ with the continuation that makes a covered leaf.
]

The initial condition is true, so the last continuation has exactly the unconditional leaf guarantee of Section 3. This constructs $T(H)$.

== A witness revision, step by step

Take $P(b) ⇒ exists z P(z)$ with distinct variables $a,b$, and the proof obtained from $P(b) ⇒ P(b)$ by existential right and exchange. Set $n=2$. Then $M=3$ and $q=6$. In the grid case $P(a)=5$, $P(b)=2$, the dummy witness $a$ gives total $5-2=3$. Simulation reads the source term $b$. Its index $2$ challenges $5$, so the saved continuation runs again with $b$. The new total is zero. Expansion uses $b$ on the right, exposing $P(b) ⇒ P(b)$.

This trace describes one case. The other cases are combined by Lemma 1. On a case where $P(a) ≤ P(b)$ the first candidate already works, and the source inference need never be inspected there.


#pagebreak()
= Closing the grid gap by integer projection

Fix a leaf $J$. Discard all rows except its ordinary atomic rows and call the resulting list $L$. At the end we can restore the other approximated rows by external weakening. We first prove the property needed to generate a proof of $L_(1/n)$.

#claim[Lemma 5 (rounding).][For every integer $r>0$ and every assignment $w$ with $w(⊥)=r$ and $0 ≤ w(A) ≤ r$ integral, some row of $L_(1/n)$ has nonpositive total.]

*Proof.* Round each atomic value to $v(A)=floor(q w(A) / r)$ and set $v(⊥)=q$. Then $0 ≤ q w(A)-r v(A)<r$. Pick a winning row $x$ for this assignment from the leaf guarantee. Multiplying each error by its signed coefficient and adding gives
$ q S_w(x)-r S_v(x) ≤ m(x) r. $
As $S_v(x) ≤ 0$ and $n m(x) ≤ q$, it follows that $n q S_w(x) ≤ q r$. Cancel $q>0$ to obtain $S_w(x_(1/n))=n S_w(x)-r ≤ 0$. #endproof

Call this property *box coverage*. The quantifier over all positive integer scales is essential. The following elimination step may have to increase the scale to fit a point strictly between two bounds.

== Eliminating one coordinate

Write each total as $a_i+c_i X$, where $X$ is a non-bottom variable and $a_i$ involves only the other coordinates. Form a new list with one endpoint row for every $i$ and one combination for every indicated pair.
$ E_i &= a_i + max(c_i,0)r, \
  F_(i j) &= (-c_j)a_i+c_i a_j quad (c_i>0, c_j<0). $
The term involving $r$ is a multiple of bottom. Each combination cancels the $X$ terms with positive integer multiplicities.

#claim[Lemma 6 (projection).][If the original list covers every box, the projected list covers every box.]

*Proof.* Fix the other coordinates at scale $r$. Scan the projected totals. If none wins, they are all strictly positive. Compute by cross multiplication
$ b/d = max ( {0} union {(-a_i)/c_i ∣ c_i>0} ), quad d>0. $
The endpoints with $c_i>0$ imply $b<d r$. For each positive coefficient, $d a_i+c_i b ≥ 0$. For $c_j ≤ 0$ we have strict positivity. Indeed $E_j=a_j>0$ suffices if $b=0$ or $c_j=0$. Otherwise take an attaining lower bound $b/d=(-a_i)/c_i$ with $c_i>0$. The desired strict inequality follows from $F_(i j)>0$.

Let $B=1+max_i abs(c_i)$, with empty maximum zero. Multiply the old coordinates and scale by $B d$ and set $X=B b+1$. Then $0 ≤ X ≤ B d r$ and each new total is
$ B(d a_i+c_i b)+c_i > 0. $
Positive coefficients supply strictness themselves. In all other cases the parenthesis is an integer at least one and $B>abs(c_i)$. This contradicts original coverage. The failed scan is thus impossible. #endproof

#pagebreak()
= From multiplicities to an atomic derivation

Projection has established that some constant row wins after all non-bottom coordinates have been eliminated. It remains to recover a proof in the original syntax. Rows created by projection may have arbitrary integer coefficients, so we remember how they bound sums of *original* rows.

== Lifting the certificate

A vertex is an assignment $u$ with values in ${0,1}$ and $u(⊥)=1$. For a projected row $z$, construct a nonempty multiset $K$ of rows from the preceding list satisfying
$ sum_(x in K) S_u(x) ≤ S_u(z) quad "at every vertex " u. $
For $E_i$ take one copy of row $i$, since $c_i u(X) ≤ max(c_i,0)$. For $F_(i j)$ take $-c_j$ copies of row $i$ and $c_i$ of row $j$. Their totals add exactly to the combination.

Project the finite list of coordinates occurring in the rows, skipping bottom. At the end only bottom remains. Scan the list at scale one for a row of total at most zero. It wins at every vertex because its value is constant. Lift this singleton successively through the projections, concatenating the recovered multisets. Each step is a finite search through endpoints and ordered pairs. The resulting nonempty multiset consists of rows of $L_(1/n)$. Concatenate its occurrences into one ordinary row $y$. Then $S_u(y) ≤ 0$ for every vertex $u$.

#claim[Lemma 7 (pairing).][An ordinary row $y$ with nonpositive total at every vertex has a finitary proof as a singleton hypersequent.]

*Proof.* Induct on the length of $y$. If no positive occurrence remains, start with the empty row and use left weakening. Otherwise take $+A$. If $-A$ is present, remove the pair, recurse and mix with identity. Their combined contribution was zero.

Suppose $-A$ is absent. Assign one to $A$ and bottom and zero elsewhere. Without a negative bottom the total would be positive. Remove $-⊥,+A$. To see why the remainder wins, take any vertex and raise $A$ to one. The remainder cannot decrease because it contains no $-A$. At the raised vertex the removed pair contributes zero. The remainder thus wins there and also at the original vertex. Recurse and mix with the bottom axiom. Exchange restores the desired order. #endproof

Split the resulting row back into the multiset, contract duplicate rows, and weaken and permute to the required leaf context. The implementation first checks the simpler bound obtained by replacing every non-bottom contribution by its maximum. A row passing this test goes directly to Lemma 7.

== Example with two necessary alternatives

Take $P ⇒ Q ∣ Q ⇒ P$ at $n=2$. The approximated totals are $2Q-2P-r$ and $2P-2Q-r$. Each can be positive at a vertex. Eliminating $P$ gives a combination with two copies of each row and total $-4r$. Pair the four positive occurrences of each atom with their negative copies, weaken by four left bottoms, and split into four rows. External contraction leaves the two desired alternatives. The algorithm need not minimize multiplicities. In this example one copy of each row would also work.

#pagebreak()
= Reconstructing the logical inferences

Write $D(x;G)$ informally for a finitary proof of $x ∣ G$, and let $u$ be a block of signed occurrences. We now show that every constructor of the expansion tree preserves derivability after approximation. All contexts in this section are already scaled unless explicitly indicated.

== Multiplication, division and interpolation

Mix gives $D(k x;G)$ from $D(x;G)$ for positive $k$. At zero use the empty row and external weakening. Conversely for $k>0$ split $k x$ into $k$ rows and contract to $x$. These operations multiply and divide a *whole* row, including any bottom it contains.

From $D(n u x;G)$ and $D(x;G)$ obtain $D(i u x;G)$ for each $0 ≤ i ≤ n$. Mix $i$ copies of the first proof with $n-i$ copies of the second, permute using
$ i(n u x) (n-i)x quad ≡ quad n(i u x), $
and divide by $n$. Here $≡$ denotes equality up to permutation, and parentheses delimit the block being repeated.

== Implication and existential right

For implication right put $u=(-A,+B)$ and $x$ equal to the scaled residual row, including its single left bottom. Interpolation gives all rows $i u x$. Applying implication right to consecutive rows $((i+1)u x, i u x)$ yields $+(A → B), i u x$. Repeat with this shorter family until only $n$ copies of the implication and $x$ remain. This accounts for both premises at every inference.

For implication left the premise has rows $n(-B,+A)x$ and $x$. To replace one pair in the first row, externally weaken by the remaining row required as the second component of the ordinary implication-left rule. Apply that rule and repeat. Add the same $n$ left implications to the original second row by left weakening and contract the two identical rows. Existential right simply replaces each of the $n$ instances using the recorded term.

== Existential left and freshness

We need substitution on finitary proofs. Induct on the proof, mapping the substitution through each row. At existential right, substitution into an instance agrees with instantiating the lifted body at the substituted term. At existential left, lift the substitution under the new binder. It fixes index zero and sends each successor to the shifted image of the corresponding old variable. The transformed premise is therefore exactly the fresh premise of the transformed conclusion.

Now apply the renaming recorded at the tree node. It sends the fresh parameter to index zero and shifts all old variables. For $n=1$ the ordinary rule now applies. With $n=k+1$, let $a$ be this parameter and $b$ a further fresh parameter. By substitution obtain two proofs, one containing $k+1$ copies of $-B(a)$ and one containing $k+1$ copies of $-B(b)$, with identical residual row $x$ and side context $G$. Both parameters are fresh for $x,G$ and the other free variables of the body.

Mix $k$ copies of the first proof with one of the second. Divide by $k+1$ to get $k(-B(a)), -B(b), x ∣ G$. Apply existential left to $b$, which occurs nowhere else. Recurse on $k$ with the new left existential in the residual row. At zero copies substitute away the unused parameter. This proves the scaled rule without identifying distinct eigenvariables.

Finally undo each focus permutation on the repeated blocks and contract the retained copy. Induction on the expansion tree, with Section 8 as its base, proves the main theorem. #endproof

#pagebreak()
= Termination and formal verification

The computation separates the source proof, the finite expansion tree and the output proof. The data passed between stages explain why their termination arguments can be given independently.

#rowtable(
  [*Operation*], [*Reason it terminates*],
  [Specialization and simulation], [Structural recursion on the well-founded source and then on its selected finite derivation.],
  [Formula coverage], [Instantiation removes one quantifier. Each challenge in a given witness computation strictly decreases its index.],
  [Case combination], [The grid has $q+1$ possible values. Combining two solutions composes functions already constructed.],
  [Winning rows], [Each recursive logical decomposition lowers the connective count of its selected row.],
  [Atomic proofs], [Projection consumes a finite list of coordinates. Lifting scans finite lists, and pairing shortens the row.],
  [Reconstruction], [Recursion on the expansion tree and on the number of copies in each scaled inference.],
)

The bound of $q$ strict decreases applies to a single chain of challenges. It does not bound the number of branches. A continuation can run many times, projection can generate every pair of opposite signs, and mixing duplicates subderivations. The construction provides no small proof-size bound.

== The Lean interface

The implementation uses Lean 4.36.0. Its public function has the following type, with #raw("Proof H") the original inductive derivation type and #raw("ordinaryH") the sign condition from Section 2.

#algo[#raw("def approximant {H : Hyper} (π : Proof H) (o : ordinaryH H)\n    (n : Nat) (hn : 0 < n) :\n    {p : Proof (H.map (apx n)) // finitary p}", block: true)]

The first projection is the proof tree. The second certifies recursively that cancellation and approximation occur nowhere in it. The function #raw("GL.eliminate") applies the final approximation rule to the family indexed by $i ↦ i+1$. Computation is relative to the premise functions supplied by the input. If those functions themselves are noncomputable, there is no general promise of executable evaluation for that input.

The implementation of the main result depends on #raw("propext") and #raw("Quot.sound"). The audit excludes #raw("Classical.choice") and any extra axiom from the public transformation. This is a statement about the declarations used by the algorithm. The distribution also contains independent classical proofs. No local cut-reduction relation or exact finitary elimination theorem is asserted.

To reproduce the checks, run #raw("lake build"), then #raw("lake env lean CheckDirect.lean") and #raw("lake env lean RunDirect.lean"). The latter traverses eleven computed trees. For example, the bound-variable identity at $n=1$ produces 2,065 nodes.

== References

#set par(justify: false, leading: .48em, spacing: .6em)
#set text(size: 10.4pt)
\[1\] Matthias Baaz and George Metcalfe. Herbrand’s theorem, Skolemization and proof systems for first-order Łukasiewicz logic. _Journal of Logic and Computation_ *20*(1), 35–54, 2010. #link("https://doi.org/10.1093/logcom/exn059")[doi:10.1093/logcom/exn059].

\[2\] Jin Wei. Approximate completeness of hypersequent calculus for first-order Łukasiewicz logic. 2024. #link("https://arxiv.org/abs/2412.04843")[arXiv:2412.04843].

