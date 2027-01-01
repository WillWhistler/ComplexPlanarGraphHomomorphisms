module

public import SymPlGH.Even.Direct.White.WhitePetalRegionNatural
public import SymPlGH.Even.Direct.White.WhitePetalInterior

/-!
# The interior of the petal from a plane disk of natural nodes

Lemma 14.11 (its tensor `ψ'` in `V ⊗ Y` has the structural form `ψ' = L ω_N` of Section 14, with `L`
natural for `A_L`, since owners are natural and `A_R`-vacua are `A_L`-transparent) and Section 14 (the body is read
from it). A disk of nodes on its outer ribbons (`DiskOn`, every labelling of the ports
reduces by label steps to one boundary row) closed by the boundary row is plane: the closed rows reduce to the two
boundary rows and then to one empty row, the rows of the map with no darts (`rowsPlanar_of_diskOn_two`,
`rowsPlanar_of_diskOn_one`). So the naturality of a plane old region (`ReplayTable.regionValue_natural`,
`ReplayTable.regionValue_natural_one`) gives the input of the fold from a disk of nodes natural for the passage of
the strand of the hub: `ReplayTable.petalInterior_of_disk` and `ReplayTable.petalInteriorClear_of_disk`.

* `flatten_map_snd`, `rowsPlanar_of_diskOn_two`, `rowsPlanar_of_diskOn_one`.
* `ReplayTable.petalInterior_of_disk`, `ReplayTable.petalInteriorClear_of_disk`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner

/-- Flattening the rows of nodes is the flat map of the rows. -/
theorem flatten_map_snd (O : List MacroVertex) : (O.map Prod.snd).flatten = O.flatMap Prod.snd := by
  simp [List.flatMap]

/-- **A disk on its output and input, closed by its boundary row, is plane.** -/
theorem rowsPlanar_of_diskOn_two {O : List MacroVertex} {IO : List ℕ} {u w : ℕ} (nd : (u :: w :: IO).Nodup)
    (ports : (O.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)]))
    (disk : DiskOn O [u,w]) : RowsPlanar flipEnd' (O.map Prod.snd ++ [[(w,false),(u,true)]]) := by
  have nd' : ([(w,false),(u,true)].map Prod.fst ++ IO).Nodup := by
    have : ([(w,false),(u,true)].map Prod.fst ++ IO) = w :: u :: IO := rfl
    rw [this]
    exact (List.Perm.swap u w IO).nodup_iff.mpr nd
  have ends := regionEnds_two ports
  have ndAll : (O.flatMap Prod.snd ++ [(w,false),(u,true)]).Nodup := ends.nodup_iff.mpr (ribbonEnds_nodup nd')
  have ndO : (O.map Prod.snd).flatten.Nodup := by
    rw [flatten_map_snd]
    exact List.Nodup.of_append_left ndAll
  obtain ⟨BO,hBO,hmem,steps⟩ := disk (O.map Prod.snd) (by simp [List.map_map, Function.comp_def]) ndO
  have uIO : u ∉ IO := fun h => by simp [h] at nd
  have wIO : w ∉ IO := fun h => by simp [h] at nd
  have uw : u ≠ w := fun e => by simp [e] at nd
  -- the boundary row reads `u` unflagged and `w` flagged
  have port : ∀ x ∈ BO, x ∈ IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(w,true)] := fun x hx =>
    ports.subset (by rw [← flatten_map_snd]; exact hmem x hx)
  obtain ⟨x₁,x₂,rfl⟩ : ∃ x₁ x₂, BO = [x₁,x₂] := by
    rcases BO with _ | ⟨x₁,_ | ⟨x₂,_ | ⟨x₃,rest⟩⟩⟩ <;> simp at hBO
    exact ⟨x₁,x₂,rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hBO
  obtain ⟨h₁,h₂⟩ := hBO
  have e₁ : x₁ = (u,false) := by
    have := port x₁ (by simp)
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | rfl | rfl
    · exact absurd (h₁ ▸ ha) uIO
    · exact absurd (h₁ ▸ ha) uIO
    · rfl
    · exact absurd h₁.symm uw
  have e₂ : x₂ = (w,true) := by
    have := port x₂ (by simp)
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) | rfl | rfl
    · exact absurd (h₂ ▸ ha) wIO
    · exact absurd (h₂ ▸ ha) wIO
    · exact absurd h₂ uw
    · rfl
  subst e₁
  subst e₂
  have all := (steps.append_rows [[(w,false),(u,true)]]).trans (closeSteps_two u w)
  have flat : (O.map Prod.snd ++ [[(w,false),(u,true)]]).flatten = O.flatMap Prod.snd ++ [(w,false),(u,true)] := by
    simp [List.flatMap]
  refine rowsPlanar_of_labelSteps all (by rw [flat]; exact ndAll) (fun r b h => ?_) rowsPlanar_empty
  rw [flat] at h ⊢
  exact ends.symm.subset (ribbonEnds_mate (ends.subset h))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The input of the fold from a disk of natural nodes** (Section 14): nodes `O` reading the loop ribbon
`u` (word `Y`) unflagged, the ribbon `r` of the gathered vacuum (word `N`) flagged and the two ends of their internal
ribbons `IO`, a disk on `u`, `r`, each node natural for the passage of the strand of the shore `s` on its ports of
old letters, are the interior of the petal in the form `ψ' = L ω_N`. -/
theorem petalInterior_of_disk [CharZero K] (m : Macro) (wf : m.WellFormed) (s : Bool) (N Y : Word) (u r : ℕ)
    (IO : List ℕ) (O : List MacroVertex) (sub : O.Subperm m.2.2) (wu : macroWord m u = Y) (wr : macroWord m r = N)
    (nd : (u :: r :: IO).Nodup)
    (ports : (O.flatMap Prod.snd).Perm (IO.map (·,false) ++ IO.map (·,true) ++ [(u,false),(r,true)]))
    (disk : DiskOn O [u,r])
    (nodes : ∀ v ∈ O, IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord m)))
      (nodeState T.alphabet m.1 (macroWord m) v))
    (oldPorts : ∀ v ∈ O, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    T.PetalInterior m s N Y u r IO O where
  ports := by
    have e : portList O = (O.flatMap Prod.snd).map Prod.fst := by simp [portList, List.map_flatMap]
    rw [e]
    refine (ports.map Prod.fst).trans ?_
    simp [List.map_map, Function.comp_def]
  nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  natural := T.regionValue_natural m wf s O sub IO u r Y N wu wr nd ports (rowsPlanar_of_diskOn_two nd ports disk)
    nodes oldPorts
  disk := disk

end ReplayTable

end SymPlGH.Record.Direct
