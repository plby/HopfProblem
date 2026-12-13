# Native lower homology — direct degree-five substitution

2026-09-19. CANONICAL, independent ordinary review GO; no corrections.
This is integration of established receipts, not a new vanishing proof.

## Statement and retained inputs

Let M be the actual native zero-center and O the original glued carrier.
All homology has integer coefficients. We retain the existing comparison
homeomorphism c:M→O and its induced homology isomorphisms c_k. The retained
lower-degree receipts say that H_1(O), H_2(O), H_3(O) and H_4(O) are trivial.
Separately, the established direct native receipt says that H_5(M) is
trivial. It is already proved; its proof is not repeated here.

The unchanged conclusion is: for every natural-number degree k satisfying
0<k<6, any two classes in H_k(M) are equal, and hence H_k(M) is trivial.
No additional hypothesis on M, c or these homology groups is introduced.

## Proof

Fix such a degree k. First distinguish whether k=5, while the target is
still homology of the native carrier M.

If k=5, the direct native fifth-homology receipt gives equality of any two
classes in H_k(M) immediately. No comparison with O is used in this case.

If k≠5, the inequalities and integrality of k imply k∈{1,2,3,4}: positivity
gives k≥1, and k<6 gives k≤5, leaving exactly those four possibilities.
Use the corresponding retained receipt to know that H_k(O) is trivial.
For arbitrary a,b∈H_k(M), their images c_k(a) and c_k(b) are equal, because
any two elements of H_k(O) are equal. The induced map c_k is an isomorphism
and therefore injective, so a=b. In particular every class equals zero.

These cases exhaust all allowed k and prove precisely the unchanged
conclusion. The degree-five case is settled before the old-carrier target
is introduced; a native theorem is never applied to a class on O.

## Scope and separate source provenance

Equality transport along an injection into a trivial group is FREE and
already available; no new general lemma is needed. Choosing these particular
receipts and the existing comparison is the CHARGED application. Comparison
is honestly retained for H1–H4. This argument says nothing new about H0 or
H6, removes no lower-degree supplier and changes no worlds, arrows or final
endpoint statements. No whole-comparison elimination or measured dependency
reduction is claimed. The original secondary solution remains unchanged.

The intended existing owner is W4W1/CenterSphereCohomology.lean, theorem
centerHomology_subsingleton (currently line134). Its public natural-degree
range and native chains-homology conclusion remain unchanged. The current
body first builds an old-carrier H1–H5 receipt and then transports; only the
outer native k=5 case is to be separated before that retained lower branch.

Exact retained lower inputs are:

- SpecialPeriods.Threefold.LowDegrees.singularH1_subsingleton;
- ThreefoldHomology.SecondDegree.homologyTwo_subsingleton;
- ThreefoldHomology.ThirdDegree.homologyThree_subsingleton;
- ThreefoldHomology.FourthDegree.homologyFour_subsingleton.

The SAME existing comparison-induced equivalence is
SingularHomology.homeomorphHomologyEquiv CenterFamily.zeroComparison at k.
The new direct input is
W4W1.CenterChargedAssembly.nativeZeroHomologyFive_subsingleton, whose native
carrier is the same actual zero-center. Its canonical ordinary source is
CENTER_NATIVE_H5_VANISHING_TEXTBOOK.md, final vanishing paragraph/HV12,
with independent ordinary GO in CENTER_NATIVE_H5_VANISHING_REVIEW.md.
Its implementation has independent Pass36 STAGED GO; root owns final
commit/gate matching. This draft does not independently certify that status.

The old FifthDegree.homologyFive_subsingleton is not needed by this new
outer case, but is not deleted or altered: other consumers retain it.
No H5 reproof, new geometry, helper, exact signature, code/probe/compiler,
production edit, closure measurement, job inspection, child or /tmp use.
Independent ordinary GO is recorded in CENTER_NATIVE_H5_ENDPOINT_REVIEW.md.
The unchanged reviewed draft is archived in
CENTER_NATIVE_H5_ENDPOINT_TEXTBOOK_REVIEWED_DRAFT.md; additive placement is
separate in CENTER_NATIVE_H5_ENDPOINT_DECOMPOSITION.md. Axis5 remains pending.
