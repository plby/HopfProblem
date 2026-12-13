# Signed-pair surjectivity

2026-09-19. CANONICAL — independent ordinary GO without corrections.
Review: CENTER_SIGNED_PAIR_SURJECTIVITY_REVIEW.md. Reviewed draft archived
unchanged; status-only canonicalization conserves the full Statement/Proof body.

## Statement

Let E, A and B be abelian groups, written additively, and let
f : E → A and g : E → B be additive homomorphisms. Define

K = ker(g) = {c ∈ E : g(c) = 0}.

This is a subgroup of E: it contains zero and is closed under addition and
additive inverses because g is additive. The restriction f|K : K → A sends
c to f(c), and is again an additive homomorphism.

Assume that g is surjective and that f|K is surjective. Then the map

S : E → A × B,    S(e) = (f(e), −g(e)),

is surjective. Here A × B has componentwise addition. In particular S is
an additive homomorphism: additivity of f and g, together with commutativity
in B, gives −g(e + e′) = −g(e) − g(e′).

## Proof

Fix an arbitrary target (a, b) ∈ A × B. Since g is surjective, there is
y ∈ E with g(y) = −b. The negative sign in this choice compensates for
the negative sign in the second component of S.

The difference a − f(y) is an element of A. Surjectivity of f|K therefore
provides c ∈ K such that

f(c) = a − f(y).

Membership in K also gives g(c) = 0. Set e = c + y. By additivity of f,
the first component of S(e) is

f(c + y) = f(c) + f(y) = (a − f(y)) + f(y) = a.

By additivity of g, the second component is

−g(c + y) = −(g(c) + g(y)) = −(0 + (−b)) = b.

Thus S(c + y) = (a, b). Since the target was arbitrary, S is surjective.
This proves the stated forward criterion.

No splitting, injectivity, freeness, rank, finite generation or module
structure is required; only the two stated surjectivity assumptions and
the abelian-group operations were used.

---

Status/provenance: canonicalized after accepted independent ordinary GO;
original prepared under CENTER_SIGNED_PAIR_SURJECTIVITY_TEXTBOOK_HANDOFF.md
at ground f79b9dc2114f9ea3dc96e2ddb7decde4d5068e88. This isolates the general
correction argument, not any local geometric identification. No formal API,
implementation or native application is authorized by this mathematical text.
Additive placement is recorded separately in CENTER_SIGNED_PAIR_SURJECTIVITY_DECOMPOSITION.md.
