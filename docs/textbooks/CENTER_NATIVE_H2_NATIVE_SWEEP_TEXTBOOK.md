# Native zero-framed circle sweep and central-fibre compatibility

AUTHOR DRAFT — ordinary mathematics, awaiting independent review.

Scope: packet B, R3–R6 only. No generation, ambient H2 vanishing, endpoint claim, decomposition, placement, or typed ledger. The mathematical argument below takes the retained local geometry and local homology calculations as background results, explicitly stated where used. It does not take any old ambient homology conclusion as a premise. Source provenance follows the mathematical text in a separate appendix.

## Mathematical text

### Objects, markings, and precise assertion

Let R be the actual regular period family. Let P_0 be its actual cusp filling and P_j its two actual elliptic fillings. These are the open pieces used in the zero-framed construction, not closed caps substituted for them. Write U_i ⊂ P_i for the filling-to-regular transition source and h_i:U_i→R for its open transition map. The space X is the quotient of the disjoint union of R and these three fillings by the identifications x∼h_i(x). Its piece inclusions J:R→X and I_i:P_i→X are open embeddings and jointly cover X. The filling patches lie over pairwise disjoint base patches. Source sets are inverse images of the regular base patch under the filling projections. At zero framing the cusp transition is the retained cusp transition: the additional framing shear is the identity on its source. No assertion about an arbitrary extension of a transition outside its source is needed.

Use the retained real translation lattice L=Z^4 with ordered basis e_0,e_1,e_2,e_3, and put T=L_R/L and δ=e_3=(0,0,0,1). Write d:R/Z→T for d([t])=[tδ]. The circle R/Z is oriented by t increasing from 0 to 1. Every sweep uses the circle as the FIRST factor. The ordered basis for H2(T;Z)=∧²L is

    e_0∧e_1, e_0∧e_2, e_0∧e_3, e_1∧e_2, e_1∧e_3, e_2∧e_3.

Thus δ∧v has coordinates (0,0,−v_0,0,−v_1,−v_2). This fixes the relevant signs without identifying a cohomology basis with a translation basis.

For each elliptic filling let S_j be its actual central surface, k_j:S_j→P_j its central inclusion, and p_j:T→S_j the following marked covering: use the central period identification from T to the central period torus, then its finite affine quotient to the central surface. In particular it is the covering with the original twist, not a covering changed by an automorphism of L. Put c_j=I_j k_j. Let f:T→R be the regular fibre with the retained normalized slit marking, and put F=Jf.

We prove that there is a jointly continuous action A:(R/Z)×X→X obtained from the local δ translations, and jointly continuous central actions a_j with

    A(t,c_j(y))=c_j(a_j(t,y)),
    a_j(t,p_j(v))=p_j(d(t)+v).

Independently of this action and independently of any ambient H1 hypothesis, in every homology degree n≥0 we prove

    F_*=(c_j)_*(p_j)_*:H_n(T;Z)→H_n(X;Z).

Finally, under the explicit additional hypothesis H1(X;Z)=0, the central sweeps map to zero in H2(X;Z). Using the retained marked central coordinate calculation, this kills the images under F_* of the two local split-circle classes. No surjectivity of F_* is asserted or used.

### The retained local translations and their compatibility

Here are the local geometric facts being used, together with the coordinate reasons for their compatibility. They concern only the pieces, their coverings, and their transition maps.

In period coordinates the complex translation is

    (b,z) ↦ (b,z+(0,s)),   s∈C.

The period identification at every b sends the real vector tδ to (0,t). Consequently for real s=t the same translation in flat real coordinates is (b,v)↦(b,v+[tδ]). The regular deck transformations commute with this translation; the retained regular local flow is its descent. It preserves the base, is jointly continuous, obeys the additive group law, and is the identity for integral t. These are local period-family facts, not consequences of a global action on X.

On an elliptic period cover the linear part of each affine deck generator fixes (0,s). If a generator has the form z↦M_b z+b_b, then

    M_b(z+(0,s))+b_b=M_b z+b_b+(0,s).

The base coordinate of the flow is unchanged. This proves commutation with the generator and hence all its powers. The translation therefore descends to the finite affine quotient defining the filling. It restricts to the required open filling because its base projection is unchanged. It is jointly continuous, satisfies the group law, and has period one in real time, since (0,1) is the marked period δ.

The cusp has a different description, and its gauges must not be omitted. On the toric space use the fibre-torus multiplier whose two fibre entries are

    (1, exp(2πis));

its time entry is 1. The associated toric action preserves the time coordinate and therefore the chosen tube. On each toric chart it scales the chart coordinates by the characters of this multiplier, so the map of (s,x) is jointly continuous even on toric divisors. Its integer-time multiplier is the identity. The actual cusp deck transformations are the corrected, or twisted, fan translations: an ordinary fan translation combined with a variable fibre multiplier depending on the time coordinate. A constant fibre multiplier commutes with the ordinary fan translation; it also commutes with the variable multiplier because it leaves time fixed and fibre-torus multiplication is commutative. It therefore commutes with the full corrected deck transformation for every lattice element, with the actual correction function. Thus it descends to the actual cusp quotient, not merely to an uncorrected toric model.

For clarity, joint continuity survives this descent. For a group acting by homeomorphisms, its orbit projection q is an open surjection: q^{-1}(q(V)) is the union of the translates of V. If q is open and surjective, id_Y×q is also open and surjective for any space Y, by checking open rectangles, and hence is a quotient map. Apply this with Y=C to the jointly continuous map upstairs. Invariance of the quotient-valued map on each fibre of id_C×q gives a well-defined continuous map downstairs. This applies to the cusp deck quotient and the elliptic affine quotient. The same principle applies in regular covering coordinates. Alternatively, the retained local joint continuity results give exactly these conclusions on the same piece topologies. No continuity conclusion is inferred from continuity in x separately for each s.

Here is the comparison on the actual overlaps. On the punctured cusp take the surjective logarithmic covering, with coordinates (w,z), where w is the logarithmic base and z∈C². Its total cusp map Q and its regular-family map B satisfy

    φ_0(s,Q(w,z))=Q(w,z+(0,s)),
    h_0(Q(w,z))=B(w,z),
    B(w,z+(0,s))=φ_R(s,B(w,z)).

The middle equality is the retained period-agreement identity for the actual cusp-to-regular map, including its correction/gauge. It is not an assertion that all gauges may be dropped. Given x∈U_0, choose a logarithmic lift. The first and third equations then give h_0φ_0(s,x)=φ_R(s,h_0x). The source condition is preserved because time, hence the base, is preserved. This argument uses surjectivity only over the punctured source, where that covering exists; it does not incorrectly choose logarithms on the central cusp fibre.

For the elliptic overlap, the logarithmic gauge on a cover is addition of a vector a(w)P_b(v), depending on the base but not on z. It commutes with translation by (0,s), since

    (z+(0,s))+a(w)P_b(v)=(z+a(w)P_b(v))+(0,s).

The period map to the regular family also commutes with that translation. Lifting a point of the punctured filling to its logarithmic cover, applying these two equalities, and projecting proves h_jφ_j(s,x)=φ_R(s,h_jx). The source is preserved by the unchanged base. These are the actual filling transitions, not ungauged replacements.

In summary, the local maps φ_i:C×P_i→P_i (and φ_R) have the following established properties: joint continuity; base preservation; φ_i(0,x)=x; φ_i(s+t,x)=φ_i(s,φ_i(t,x)); integral-time identity; and equivariance of every filling-to-regular transition on its source. These facts precede and do not depend on assembling any ambient action.

### Direct descent on the native quotient, including product continuity

Restrict real time in the preceding local maps. We first descend time separately on each piece. If t′−t is an integer, the group law and integer-time identity give φ_i(t′,x)=φ_i(t,x). Hence

    α_i([t],x)=φ_i(t,x)

is well-defined. The projection R→R/Z is an open surjection: the inverse image of the image of an open set is the union of its integer translates. Its product with the identity of P_i is therefore a quotient map, by the open-rectangle argument just given. The continuous map (t,x)↦φ_i(t,x) factors through that product projection, proving joint continuity of α_i. This verifies period-one descent topologically, not just set-theoretically. The same statements hold on R.

Define A by

    A(t,Jx)=Jα_R(t,x),
    A(t,I_i x)=I_iα_i(t,x).

To prove independence of representative, it suffices to check the generating identifications of the quotient. If x∈U_i then α_i(t,x)∈U_i by base preservation. The overlap equation gives

    I_iα_i(t,x)=J h_iα_i(t,x)=Jα_R(t,h_i x).

Thus both representatives of each generator relation have the same image. Equality propagates through reverse relations and finite chains, proving well-definedness for the full generated equivalence relation. In the star description, regular-to-filling transitions are the inverses of these maps; their compatibility also follows by applying the displayed equation to the inverse image. Distinct filling patches have no mutual overlap. Consequently no extra unverified gluing relation remains. At the cusp, replacement of the zero-framing transition by the retained one is legitimate both at x and at α_0(t,x), because both belong to its source. Nothing is claimed off source.

To prove joint continuity of A, use the open cover of (R/Z)×X by (R/Z)×J(R) and (R/Z)×I_i(P_i). On such an open set its expression is

    (t,x) ↦ I_i α_i(t,I_i^{-1}x)

or the analogous expression with J. The inverse here is the continuous inverse to the open embedding onto its image. Each expression is continuous in the pair (t,x), so A is continuous on the entire product: the inverse image of an open set is the union of its open inverse images within these covering open sets. This argument needs neither compactness nor a general assertion that arbitrary quotient maps remain quotient after taking products.

The identity and group laws for A can be checked on any piece representative, where they are the local laws. Base preservation likewise holds on every representative. This constructs the native action without using a homeomorphism from X to another ambient space.

### Central action and identification with the previously computed local action

The surface S_j is the quotient of the marked central period torus by its finite affine group. Its linear generators fix the real direction δ by the central specialization of the elliptic calculation above. Translation by d(t) therefore commutes with those generators, including their affine parts. Define

    a_j(t,p_j(v))=p_j(d(t)+v).

Surjectivity of p_j and commutation with the quotient relation prove that this is well-defined. The marked period homeomorphism followed by the finite orbit projection is an open surjection. Thus id_(R/Z)×p_j is a quotient map, and the displayed formula with continuous addition on T proves joint continuity of a_j. Its action laws follow by lifting to T.

In filling coordinates, the central inclusion of p_j(v) is the elliptic quotient representative (0,v). Translating it gives (0,v+d(t)); the base 0 is unchanged. Therefore

    α_j(t,k_jp_j(v))=k_jp_j(d(t)+v)=k_ja_j(t,p_j(v)).

Every y∈S_j has such a lift v. Hence α_j(t,k_jy)=k_ja_j(t,y). Apply I_j and the defining formula for A to obtain the required native central equivariance. This proof uses only the elliptic local quotient, not an ambient central-fibre identification.

There is a provenance issue in using the retained local sweep calculation: its previously chosen central action was originally defined by restricting an action on another ambient glued space. A local domain and codomain alone would not identify that action with a_j. We now give the needed identification explicitly.

Denote that previously chosen central map by b_j. Its retained geometric covering calculation is

    b_j(t,p_j(v))=p_j(d(t)+v).

This calculation itself has a geometric explanation independent of ambient homology: for real t the old action restricted to the elliptic chart is the very same local translation φ_j(t,−); on a central covering representative (0,v) this gives (0,v+d([t])). The old central inclusion is injective, so restricting back to the surface gives the displayed equation. Every circle time has a real representative. No comparison between the two ambient spaces is needed in this reasoning. Crucially, we use only this chart restriction and central covering computation from that old geometric construction, never its homology conclusions.

Both b_j and a_j thus have the same values on (t,p_j(v)); surjectivity of p_j implies b_j=a_j on the full product. The cover used here is literally the same p_j: both descriptions first use the same central flat-to-period homeomorphism and then the same surface projection with the same twist. The covering used in the retained local split-class calculation also has this description. There is no unrecorded change of marking or sign. Only after this identification may the retained local sweep coordinate calculation be used for a_j.

### The normalized regular fibre and the central covering on homology

This argument is separate from the action construction. Fix j and let O_j=U_j. Write u_j:O_j→P_j for inclusion and h_j:O_j→R for the transition. The native attachment relation is the equality of continuous maps

    J h_j=I_j u_j.

Use the retained marked mapping-torus boundary of this filling. Its fibre T at boundary parameter zero maps into the punctured overlap. In the common filling coordinates this gives a continuous map b:T→O_j. More explicitly, take the boundary embedding into the punctured overlap and precompose with its marked fibre inclusion; if the overlap is initially represented in another quotient, identify it with O_j by their identical filling coordinates. The two local attachment squares state precisely that h_j b is the retained boundary fibre into R and u_j b is the retained boundary fibre into P_j. This identification changes neither torus marking nor boundary parameter.

The retained local common-fibre fact says (h_j b)_*=f_* in every degree. It is a statement about R alone: transport the boundary fibre through the regular period family to the normalized slit fibre with the retained marking. In the elliptic case the local comparison includes the specified homotopy to a point-family fibre, followed by the marked common-fibre homotopy. We use this exact equality, not a claim that arbitrary paths in a torus bundle preserve arbitrary markings.

Let r_j:P_j→S_j be the retained central retraction. The local filling calculation gives

    r_j u_j b=p_j.

Moreover the homology map of r_j is inverse to that of k_j, as follows from the local filling retraction equivalence. Equivalently one may use the retained local factorization (u_j b)_*=(k_j)_*(p_j)_*. To see the factorization from the stated facts, apply (r_j)_* to (u_j b)_* and use the displayed map equality; then apply its inverse (k_j)_*. This uses only the local filling equivalence, not any assertion about X.

Functoriality and the native attachment square now give, for every n,

    F_*=J_* f_*
       =J_* (h_j b)_*
       =(J h_j b)_*
       =(I_j u_j b)_*
       =(I_j)_*(k_j)_*(p_j)_*
       =(c_j)_*(p_j)_*.

No sweep, ambient homology vanishing, or regular-inclusion surjectivity entered this equality.

### Sweep naturality and the conditional split-class consequence

For any jointly continuous map B:(R/Z)×Y→Y define its sweep by

    Sw_B(z)=B_*([R/Z]×z),

where the positive circle is first in the singular cross product. This is an additive map H_n(Y;Z)→H_(n+1)(Y;Z). If g:Y→Z is continuous and D(t,g(y))=g(B(t,y)), naturality of the singular cross product and functoriality give

    Sw_D(g_*z)
      =D_*(id×g)_*([R/Z]×z)
      =(D∘(id×g))_*([R/Z]×z)
      =(g∘B)_*([R/Z]×z)
      =g_*Sw_B(z).

This is general singular-homology mathematics; no action laws, separation condition, or project-specific vanishing theorem is required. Applied to c_j and the proved central equivariance it gives

    (c_j)_*Sw_(a_j)(v)=Sw_A((c_j)_*v).

Assume now, and only now, H1(X;Z)=0. For v∈H1(S_j;Z), (c_j)_*v=0. Additivity of Sw_A proves (c_j)_*Sw_(a_j)(v)=0.

To state exactly the remaining local input, use the retained integral central coordinate isomorphisms E_j^1:H1(S_j;Z)→Z² and E_j^2:H2(S_j;Z)→Z², with their fixed order and orientations. Let σ_j∈H2(T;Z) be the retained marked split-circle class, with torus coordinates (0,twist_j(0),0,twist_j(1),0,0). Let m_j be the retained fibre norm index, s_j the retained second-degree source shear, and q_j its integral shear correction. The retained local calculation, now applicable because a_j=b_j, is

    m_j q_j=s_j,
    E_j^2(Sw_(a_j)(v))=(−q_j(E_j^1v)_1,−(E_j^1v)_1),
    E_j^2((p_j)_*σ_j)=(s_j,m_j).

These statements specify the coordinate normalization being consumed; they are local computations, not conclusions obtained from H1(X)=0. In particular, their negative signs use the circle-first convention fixed above.

Set v_j=(E_j^1)^{-1}(0,1), and z_j=−Sw_(a_j)(v_j). Then E_j^2(z_j)=(q_j,1). Additivity of E_j^2 and m_jq_j=s_j give

    E_j^2(m_j z_j)=(s_j,m_j)=E_j^2((p_j)_*σ_j).

Injectivity of the LOCAL coordinate isomorphism proves (p_j)_*σ_j=m_j z_j. The conditional sweep-kernel statement gives (c_j)_*z_j=0. Therefore the independently proved fibre comparison yields

    F_*σ_j=(c_j)_*(p_j)_*σ_j=m_j(c_j)_*z_j=0.

This multiplies a known zero class; it never cancels m_j in H2(X;Z). It assumes no torsion-freeness of H2(X;Z). The indices m_j and corrections q_j are not the later integers 2 and −3. Nothing here proves cyclic generation or H2(X;Z)=0.

## Source and provenance appendix (outside the mathematical text)

This appendix records bounded source evidence, not a new dependency audit, formal acceptance, or implementation design.

Declared task ground: ~/hopf, center-solution at d335e3ff81d5005efed7359527ba08ad64f95654 plus frozen Pass64 additions. Live plan reports assembly blob 620263d541435d6c4be333ce937c5e55fd34d464. These are coordinator identities; no git gate was rerun. Root may commit unchanged sources without affecting this draft.

Read collaboration-protocol.md, lean-protocol.md and hopf/AGENTS.md. No nested AGENTS.md was found under the two source subtrees Hopf and W4W1. Read the live CENTER_REDUCTION_PLAN.md and the R3–R6 portion and supporting census of CENTER_NATIVE_H2_REMAINDER_PLAN.md, whose coordinator-checked hash is 5041fa5ee993cfb8ee668bce711d3d10605c48bfb4f85165a5ea0fa7479d8cd2.

Abbreviations below: IH = Hopf/Proof/LCP/IntegralHomology.lean; BT = Hopf/Proof/LCP/BoundaryTopology.lean; CF = W4W1/CenterFamily.lean; CA = W4W1/CenterChargedAssembly.lean. All paths are under ~/hopf.

- Actual quotient and transition sources: CF 246–275, 320–419. In particular localOverlap_zero_eqOnSource is used only on source; zeroComparison is NOT used.
- Native attachment squares and common-coordinate bridge: CA 389–469 and 557–628. The bridge has an old-overlap representation, but its two continuous-map squares have local codomains R and P_j. Only those squares are used, never an ambient comparison.
- Local translations: IH 12884–12923 gives the vector and period-cover formula. IH 13350–13395 gives regular flow and joint continuity. IH 13421–13474 gives elliptic generator commutation. IH 13917–13997 packages the three LOCAL flows, projection, overlap, integer periods and JOINT continuity. The following ambient flow definition at 14001 is not the definition of the new action.
- Actual cusp, including correction: IH 12492–12539, 12643–12690, 12738–12751, 12857–12882. In particular fibreMultiplier_variableMultiplier_commute and fibreMultiplier_twistedTranslate_commute explicitly include the cusp gauge; no uncorrected-cusp substitution is made. Overlap logarithmic equations and surjectivity argument: IH 13132–13238; actual specialization 13399–13419. Elliptic gauge commutation: IH 13744–13782 and 13858–13913.
- Central local construction and provenance check: IH 14630–14692 fixes δ and the positive loop; IH 14694–14701 identifies the real period direction. IH 14707–14769 supplies the local central-cover inclusion and local flow calculation. IH 14597–14612 shows that the old centralActionMap is indeed defined through an OLD ambient action. Its covering formula IH 14802–14811 is used solely to identify it with the independently constructed a_j; IH 14773–14798 displays the geometric derivation from the same local elliptic flow. No old homology conclusion occurs in this identification.
- Identical cover marking: IH 12061–12069 and 14707–14718, together with BT 4886–4889 and 5062–5065, show the same period-cover composite. IH 15896–15899 identifies that cover with surfaceCover.
- Fibre comparison: BT 962–972 defines boundaryToOverlap and both attachments through that same continuous map; BT 999–1004 identifies it with the actual elliptic boundary inclusion in filling coordinates. Thus the map b in the proof is the inverse of the CA common-coordinate bridge composed with boundaryToOverlap and the parameter-zero fibre inclusion. BT 1043–1049 identifies the boundary-fibre composites; IH 12071–12086 gives the exact central retraction composite; IH 15458–15483 gives the common regular fibre; IH 15539–15579 supplies the LOCAL filling homology factorization. IH 15511–15537's OLD ambient comparison was read for context but is not a premise of the native proof.
