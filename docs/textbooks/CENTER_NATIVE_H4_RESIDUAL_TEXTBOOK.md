# Native fourth homology: local residual kernel and vanishing

2026-09-19. CANONICAL — independent ordinary review GO, no corrections.
This is a continuation of the reviewed native fourth-homology kernel proof,
not a claim that its equivalence is already formally implemented. All homology
groups have integer coefficients. No ambient-carrier comparison is an input.

## Statement and fixed data

Let M be the native zero-framing center. Retain the regular piece R, three
filling pieces P_i, local overlaps W_i, and actual local attachment maps
u_i:W_i→R and v_i:W_i→P_i from the preceding proof. Set

    X=∏_i H_3(W_i),   A=H_3(R),   B=∏_i H_3(P_i),
    F(t)=Σ_i(u_i)_*t_i,   G(t)=((v_i)_*t_i)_i,
    S'(t)=(F(t),−G(t)).

Use as a mathematical input the previously reviewed isomorphism

    Θ:H_4(M)→ker(S'),   Θ(a)=J_3(E_3(δ_3(a))).          (1)

The connecting map δ_3 is for the same ordered native cover. E_3 is its fixed
overlap coordinate map and J_3 the product of the actual native-to-local
overlap bridges. None is replaced by an arbitrary isomorphism or rescaled.

For each i let D_i be the local mapping-torus boundary model. The actual
coordinate isomorphism L_i:H_3(W_i)→H_3(D_i) and its inverse satisfy

    d_i L_i=(v_i)_*,       e_i L_i=(u_i)_*,              (2)

where d_i:H_3(D_i)→H_3(P_i) and e_i:H_3(D_i)→A are the actual filling and
regular attachment maps. Put

    C=∏_i ker(d_i),      T:C→A,   T(c)=Σ_i e_i(c_i).

Retain the following degree-three LOCAL geometric receipts. Their proof
provenance is recorded separately below; they are not ambient homology facts.

* There is a fixed source projection p:A→D and a cap-source map s:C→D
  satisfying s=pT. Here D is the regular family's degree-two source kernel.
* There is a fixed reference tuple ρ∈C with s(ρ)=0. Every c∈C satisfying
  s(c)=0 has the form c=kρ for an integer k.
* The map k↦kρ is injective. More concretely, a fixed cusp Wang coordinate
  takes kρ to a vector whose specified component is 2k. Thus equality of
  two such tuples implies 2k=2l and hence k=l in the integers.
* There is an injective homomorphism j:ℤ→A, the actual regular-fiber cyclic
  inclusion with its fixed positive coordinate, with ker(p)=image(j).
* The actual local reference-class normalization is T(ρ)=j(1). This is
  the retained geometric normalization coming from the cusp-negation and
  regular-family calculation, with the same reference tuple and same j.

Under these inputs we prove ker(S')={0}, and consequently H_4(M)={0}.
Before using the last normalization, we identify the kernel exactly with
the integer residual kernel for the uniquely defined coefficient r below.

## Signed local kernel to cap-regular kernel

The condition S'(t)=0 says F(t)=0 and −G(t)=0. In an abelian group the
second condition is equivalent to G(t)=0, by applying negation. Thus it
is equivalent to F(t)=0 and all (v_i)_*t_i=0. This equivalence of zero
conditions does not replace the signed map by an unsigned map.

Given t∈ker(S'), equation (2) puts each L_i(t_i) in ker(d_i). Define

    Λ(t)=(L_i(t_i))_i ∈ C.

The other square in (2) gives T(Λ(t))=F(t)=0. Hence Λ maps ker(S') to
ker(T). Conversely, for c∈ker(T) define t_i=L_i^{-1}(c_i). Then (2) and
L_iL_i^{-1}=identity give (v_i)_*t_i=d_i(c_i)=0. They also give
F(t)=Σ_i e_i(c_i)=T(c)=0. Consequently S'(t)=(0,−0)=0.

These two constructions are inverse: starting with t gives component
L_i^{-1}(L_i(t_i))=t_i; starting with c gives L_i(L_i^{-1}(c_i))=c_i.
The kernel memberships introduce no additional data affecting equality.
The maps preserve sums and zero componentwise because each L_i and its
inverse do. Therefore

    Λ:ker(S')→ker(T)                                    (3)

is an isomorphism of abelian groups, and hence of integer modules. Its
forward and inverse maps are the actual boundary coordinate maps, not merely
an identification of ranks. In particular all regular sums in (3) use (2).

## The fixed residual coefficient and zero regular sums

Since p(T(ρ))=s(ρ)=0, the equality ker(p)=image(j) supplies an integer r
such that j(r)=T(ρ). Injectivity of j makes r unique. This defines the
residual coefficient using the already fixed maps and reference tuple;
we do not choose a new generator to force a normalization.

For every integer k, additivity implies

    T(kρ)=kT(ρ)=k j(r)=j(kr).                           (4)

Here integer multiplication on the argument of j agrees with repeated
addition and its extension to negative integers. Formula (4) holds for
all integers, without a positivity restriction.

We now prove the exact characterization

    T(c)=0 ⇔ there exists k∈ℤ with c=kρ and kr=0.         (5)

If T(c)=0 then s(c)=p(T(c))=0. The retained local cap-source calculation
therefore gives c=kρ. Formula (4) gives j(kr)=0=j(0); injectivity of j
implies kr=0. Conversely, if c=kρ and kr=0, formula (4) gives
T(c)=j(0)=0. In particular (5) concerns a zero actual regular sum, not
merely a vanishing source projection. The latter alone would not suffice.

## Parametrization, inverse laws and integer cancellation

Let K_r={k∈ℤ:kr=0}, the kernel of multiplication by r. It is a subgroup:
0r=0 and (k+l)r=kr+lr, while (−k)r=−(kr). Define

    P:K_r→ker(T),   P(k)=kρ.                            (6)

Equation (4) proves membership in ker(T). The identities 0ρ=0 and
(k+l)ρ=kρ+lρ prove additivity. If P(k)=P(l), injectivity of the reference
parametrization gives k=l; thus P is injective. For any c∈ker(T), (5)
supplies k∈K_r with P(k)=c; thus P is onto.

Define P^{-1}(c) to be this unique k. Its defining equality is c=kρ.
Uniqueness gives P^{-1}(P(k))=k, and the defining equality gives
P(P^{-1}(c))=c. If c=kρ and c'=lρ, then c+c'=(k+l)ρ and k+l∈K_r;
uniqueness shows that P^{-1}(c+c')=k+l. Its zero value is zero by the
same argument. Thus (6) and its inverse are integer-linear isomorphisms.

Now use the retained geometric normalization T(ρ)=j(1). Since also
T(ρ)=j(r), injectivity of the SAME j yields r=1. This implication is
algebraic; its premise is the substantial retained local geometric receipt.
For k∈K_r we have 0=kr=k·1=k. Hence K_r consists only of zero.
By (6), every c∈ker(T) equals P(0)=0. By (3), every t∈ker(S') equals
Λ^{-1}(0)=0. This proves local signed-kernel vanishing.

## Transfer through the native equivalence

Combining the exact maps gives the isomorphism

    H_4(M) --Θ--> ker(S') --Λ--> ker(T) --P^{-1}--> K_r.

For a native class a, its last coordinate is the unique integer k for which

    (L_i((J_3(E_3(δ_3(a))))_i))_i = kρ.

It satisfies kr=0 by construction. The inverse takes k to the tuple kρ,
then to (L_i^{-1}((kρ)_i))_i, then applies Θ^{-1}. The inverse laws follow
successively from the inverse laws already proved for P, Λ and Θ. This
keeps the same native connecting map and local bridges at every step.

Since K_r={0}, the image of a under this composite is zero, the same as
the image of the native zero class. Its injectivity implies a=0. Thus every
native fourth-homology class is zero; equivalently the group is trivial.
This proves no assertion about native third, second or first homology.

## Bounded provenance and classification (not part of the ordinary proof)

Source ground: ~/hopf, center-solution,
f5fe13361bc5fc4a498d55c588c097b7edd4b6e2. Read the canonical preceding
proof CENTER_NATIVE_H4_KERNEL_TEXTBOOK.md (SHA256
d6599991c02c9f0ef6ff6b861ba089e22bad9803a8511e5993920437c8b8cc52), its
ordinary GO review, and CENTER_NATIVE_H3_H4_NEXT_FRONT.md. Θ is an accepted
mathematical input, not yet a green formal supplier.

Bounded direct-source inspection in Hopf/Proof/LCP/IntegralHomology.lean:

- CapElimination.NativeCapKernel/nativeCapKernelRegularMap and
  nativeCapKernelEquiv (463–535) supply the actual component kernels, sum,
  coordinate inverses and filling square; nativeCapKernelRegularMap_equiv
  supplies the regular square. ThirdDegree.starKernelNativeEquiv (23186)
  is precisely the signed-kernel restriction, using no ambient H4 equivalence.
- ThirdSource.nativeCapKernelSourceMap_two_eq_zero_exists (17035) uses local
  Wang-coordinate source-kernel equations and componentwise injectivity to
  obtain the reference multiple. referenceClasses_smul_injective (17121)
  uses the cusp coordinate 2k. The immediate inspected source is local.
- ThirdDegree.thirdFibreCyclicMap_injective uses regular source-coinvariant
  inclusion injectivity, not the map into an old ambient carrier. The
  reference coefficient's existence (17343) uses the source-projection
  kernel and thirdFibre_range_eq; its specification and scalar formula
  give (4). nativeCapKernelRegularMap_three_eq_zero_iff (17416) gives (5)
  by the expanded source-zero/reference-multiple argument, not old H3/H4.
- residualNativeKernelEquiv (23230) has direction integer residual kernel
  to cap-regular kernel. Our final composite correctly uses its inverse.
  Its immediate construction is precisely (6) and the injection/surjection
  above. Neither homologyFourKernelEquiv nor homologyFourResidualKernelEquiv
  is an input to this draft.
- referenceFibreCoefficient_eq_one (25109) uses the actual
  PeriodFamily.Boundary.ThirdRelation.referenceClasses_regular. Its immediate
  input is referenceClasses_regular_of_cusp_negation: the regular split,
  source-zero horizontal remainder, its negation invariance and the fixed
  regular fiber generator identify the sum with thirdFibreCyclicMap(1).
  The supplied cusp invariance comes from cuspNegation_capKernel_regular_fixed
  and CuspNegation.specialCapMap/boundaryToFilling_neg. This is the named
  retained LOCAL geometry seam, not a FREE integer lemma. The entire
  cusp/torus chapter has not been re-audited.

Restriction along intertwining isomorphisms, scalar parametrization and its
inverse laws, and cancellation at r=1 are FREE algebra. The actual charts,
cap/source/fiber maps, reference tuple and its local coordinate and geometric
normalization receipts are retained CHARGED inputs. No transitive independence
claim is made. The inspected immediate inputs exposed no old ambient homology
premise; the known old-H2-dependent H3 route is neither invoked nor repaired.
No global comparison, old H4 vanishing, recognition or H5 vanishing input.
No public API, file placement, formal signature, code/probe/build/closure,
job poll or production edit was made. Independent ordinary GO is recorded in
CENTER_NATIVE_H4_RESIDUAL_REVIEW.md. The reviewed draft is archived unchanged
as CENTER_NATIVE_H4_RESIDUAL_TEXTBOOK_REVIEWED_DRAFT.md. Canonicalization changes
status/provenance only; additive placement is separate in
CENTER_NATIVE_H4_RESIDUAL_DECOMPOSITION.md. Formal prerequisites remain pending.
