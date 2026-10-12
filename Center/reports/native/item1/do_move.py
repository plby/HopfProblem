import os, re, subprocess
def run(c): subprocess.run(c, shell=True, check=True)
morse = ["MinimalSystem","MiddleBlocks","CutTransport","BeltCancellation","SurgeryHomology",
 "Rearrangement/MiddleLevel","Rearrangement/SheetArc","SurgeryCollapse/BeltIntersections",
 "SurgeryCollapse/MiddleFamilies","SurgeryCollapse/MiddlePresentation","SurgeryCollapse/OuterIndexMinimal",
 "OrderedCancellation/MiddleIndexBlocks"]
M = {"Hopf.LibShims":"Shared.Proof.LibShims",
     "Hopf.SingularHomology":"Shared.Proof.SingularHomology",
     "Hopf.SphereTopology":"Shared.Proof.SphereTopology"}
for m in morse:
    M["Hopf.Proof.Geometry.Manifold.Morse."+m.replace("/",".")] = "Shared.Proof.Geometry.Manifold.Morse."+m.replace("/",".")
imp = re.compile(r'^((?:public )?import )([A-Za-z0-9_.]+)[ \t]*\n', re.M)
def rewrite_imports(s, drop=()):
    def rep(mo):
        mod = mo.group(2)
        if mod in drop: return ''
        if mod in M: return mo.group(1)+M[mod]+'\n'
        return mo.group(0)
    return imp.sub(rep, s)
# ---- splits first (on pristine files), then whole moves, then global import rewrite
# Hopf/Recognition.lean : header 1-175, stays 176-389, moves 390-end
src=open('Hopf/Recognition.lean').read().split('\n')
assert src[175].startswith('abbrev SixSphereCube.CubeInterior'), src[175]
assert src[389].startswith('theorem AdaptedWindows.exists_canonical_basin_sphere'), src[389]
header='\n'.join(src[:175]); stays='\n'.join(src[175:389]); moves='\n'.join(src[389:])
note1='''/-! The Morse-cancellation part of `Hopf/Recognition.lean` (lines 390–3985 of that file at
`c5e216c6`), moved verbatim to `Shared/Proof/` because both the old proof and the native center's
`W2 → W1` arrow (`W4W1/CarrierCircuit.lean`) use it; declarations, names and namespaces are
unchanged.  The `SixSphereCube` and homotopy-factorisation declarations stay in
`Hopf/Recognition.lean`. -/
'''
hdr_shared=rewrite_imports(header, drop={"Hopf.LCP.IntegralHomology","Hopf.Proof.AlgebraicTopology.Hurewicz.DegreeSix","S6.TwoExceptionalGluing","S6Shortcuts"})
os.makedirs('Shared/Proof/Recognition', exist_ok=True)
open('Shared/Proof/Recognition/MorseCancellation.lean','w').write(hdr_shared.rstrip('\n')+'\n\n'+note1+'\n'+moves)
open('Hopf/Recognition.lean','w').write(header.rstrip('\n')+'\n\n\n'+stays.rstrip('\n')+'\n\nend\n')
# Hopf/Proof/Recognition.lean : header 1-172, stays 173-257, moves 258-260 (MetricSixSphere), stays 261-563, moves 564-end
src=open('Hopf/Proof/Recognition.lean').read().split('\n')
assert src[172].startswith('local infixr'), src[172]
assert src[257].startswith('abbrev MetricSixSphere'), src[257]
assert src[563].startswith('theorem MorseCancellation.native_middle_terminal_homology_subsingleton'), src[563]
header='\n'.join(src[:172]); stays1='\n'.join(src[172:257]); mv1='\n'.join(src[257:260]); stays2='\n'.join(src[260:563]); mv2='\n'.join(src[563:])
note2='''/-! The six-sphere recognition part of `Hopf/Proof/Recognition.lean` (`MetricSixSphere`, lines 258–259, and
lines 564–887 of that file at `c5e216c6`), moved verbatim to `Shared/Proof/` because both the old proof
and the native center's `W2 → W1` arrow use it; declarations, names and namespaces are unchanged.  The
`SpecialPeriods.Threefold.*` and sphere-map declarations stay in `Hopf/Proof/Recognition.lean`. -/
'''
oldnote='''/-! Proof-specific part of `Hopf.Recognition` (split by lean-agent-ide `split_module`); the stock part that is
still to be moved into `Lib/` stays in `Hopf/Recognition.lean`. Declarations, names and namespaces are unchanged. -/'''
assert oldnote in header
hdr_shared2=rewrite_imports(header, drop={"Hopf.Proof.LCP.IntegralHomology","Hopf.Recognition","S6.TwoExceptionalGluing","S6Shortcuts"})
hdr_shared2=hdr_shared2.replace("import Lib.Geometry.Manifold.ChartedSpace.Transport\n","import Shared.Proof.Recognition.MorseCancellation\nimport Lib.Geometry.Manifold.ChartedSpace.Transport\n")
hdr_shared2=hdr_shared2.replace(oldnote, note2.rstrip('\n'))
open('Shared/Proof/Recognition/SixSphere.lean','w').write(hdr_shared2.rstrip('\n')+'\n\n'+mv1.rstrip('\n')+'\n\n'+mv2)
hdr_keep=header.replace("import Lib.Geometry.Manifold.ChartedSpace.Transport\n","import Shared.Proof.Recognition.SixSphere\nimport Lib.Geometry.Manifold.ChartedSpace.Transport\n")
open('Hopf/Proof/Recognition.lean','w').write(hdr_keep.rstrip('\n')+'\n\n'+stays1.rstrip('\n')+'\n\n'+stays2.rstrip('\n')+'\n\nend\n')
# ---- whole-file moves
for old,new in M.items():
    of = old.replace(".","/")+".lean"; nf = new.replace(".","/")+".lean"
    os.makedirs(os.path.dirname(nf), exist_ok=True)
    run(f"git mv {of} {nf}")
# ---- global import rewrite
files = subprocess.check_output("git ls-files '*.lean'", shell=True, text=True).split()
files += ['Shared/Proof/Recognition/MorseCancellation.lean','Shared/Proof/Recognition/SixSphere.lean']
moved_new=set(M.values())
for f in files:
    s=open(f).read()
    mod_of_f=f[:-5].replace("/",".")
    drop = {"Hopf.DifferentialTopology"} if mod_of_f in moved_new else set()
    s2=rewrite_imports(s, drop=drop)
    if s2!=s: open(f,'w').write(s2)
print("done")
