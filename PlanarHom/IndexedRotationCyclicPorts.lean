/-
Adapted from `planar-homomorphisms-lean/PlanarHom/IndexedRotationCyclicPorts.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.IndexedRotationRows
public import PlanarHom.FinitePermutationCyclicEmbedding

/-! Exact transfer of a hosted numeric gap word to the typed incoming
face markers used by shared-vertex splicing. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.IndexedRotationCertificate
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization FinitePermutationCycles RadialPotts.Assembly
variable {n m : ℕ} (host : Fin (2*m)→Fin n) (P : Equiv.Perm (Fin (2*m)))
variable (C : LabelCertificate (P*flip m) (Fin n)) (hc : C.label=host)

 theorem rows_cyclic_markers (gs : List (Fin (2*m))) (h : CyclicSublist P (gs.map P.symm)) :
    CyclicSublist (rows host P C hc).facePerm (gs.map (fun q=>reversePerm (Fin m) (closingDart P q))) := by
  have hs : ∀q,(rows host P C hc).facePerm ((faceIndex m).symm q)=(faceIndex m).symm (P q) := by
    intro q
    apply (faceIndex m).injective
    rw [rows_face_step,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hh:=CyclicSublist.map_embedding P (rows host P C hc).facePerm (faceIndex m).symm (faceIndex m).symm.injective hs h
  have hm (q : Fin (2*m)) : (faceIndex m).symm (P.symm q)=reversePerm (Fin m) (closingDart P q) := by
    apply (faceIndex m).injective
    rw [Equiv.apply_symm_apply,closing_marker_index]
  simp only [List.map_map,Function.comp_apply] at hh
  have he : gs.map (fun q => (faceIndex m).symm (P.symm q)) =
      gs.map (fun q => reversePerm (Fin m) (closingDart P q)) := by
    apply List.map_congr_left
    intro q _
    exact hm q
  change CyclicSublist (rows host P C hc).facePerm
    (gs.map (fun q => (faceIndex m).symm (P.symm q))) at hh
  rw [he] at hh
  exact hh

end PlanarHom.IndexedRotationCertificate
