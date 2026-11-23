import Lib.Topology.MappingTorus.RelativeCohomology
open SingularCapProduct
namespace MappingTorusCohomology

theorem backFun_zero (q : ℕ) (h : 0 + q = q) : backFun 0 q q h = id :=
  funext fun i => Fin.ext (by rw [val_backFun]; simp)

theorem backFace_zero (q : ℕ) (h : 0 + q = q) : backFace 0 q q h = ContinuousMap.id _ := by
  rw [SingularCapProduct.backFace, backFun_zero, simplexMap_id]

end MappingTorusCohomology
