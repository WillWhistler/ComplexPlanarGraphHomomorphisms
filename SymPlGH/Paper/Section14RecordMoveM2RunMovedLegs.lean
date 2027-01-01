module

public import SymPlGH.Paper.Section14RecordMoveM2RunAssemblyItems
public import SymPlGH.Paper.Section14RecordMoveM2FacesY

/-!
# The legs of the moved interval after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The naming after the contraction is the naming of the merged tree before its normal form, changed by the steps of the
normal form only at the fresh key `2B + 1` (`m2Naming_of_ne`). So the moved interval, whose keys lie below `B`,
has the legs `yf` after the move (`M2Run.moved_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem readingLegs_congr_names (ws : WordProgram) {nm nm' : Naming} {l : List RItem}
    (h : ∀ it ∈ l, nm it.key = nm' it.key) : readingLegs ws nm l = readingLegs ws nm' l := by
  unfold readingLegs
  refine List.flatMap_congr fun it hit => ?_
  simp only [RItem.legs, names, h it hit]

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The naming after the contraction differs from the naming of the merged tree only at the fresh key.** -/
theorem m2Naming_of_ne (h₁ : (r.m2Tx d).Normal ∨ r.m2Tx d = .equality .nil)
    (h₂ : (r.m2Tx' d).Normal ∨ r.m2Tx' d = .equality .nil) (nm : Naming) (yf ys : List ℕ) {κ : ℕ}
    (hκ : κ ≠ 2 * r.keyBound + 1) :
    r.m2Naming nm d yf ys κ = m2BaseNaming nm r.keyBound (r.m2IK d) (r.m2OldLegs nm d) yf ys κ := by
  unfold Record.m2Naming
  change normNaming (r.m2Nf d).2.2 _ κ = _
  unfold Record.m2Nf m2Merge
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · simp only [hps, ↓reduceIte, (side_norm_items h₁ h₂ _).2]
    rfl
  · simp only [hps, ↓reduceIte, (m2Raw_norm_items _ _ h₁ h₂ _).2]
    generalize r.m2Tx d = tx
    rcases tx with ⟨_ | ⟨t, rest⟩⟩ | ⟨k₂, p₂, inv₂, c₂⟩ | ⟨kr, k, z, dd⟩ | c
    · rfl
    · rfl
    · exact mergeNaming_ne _ _ _ _ _ hκ
    · exact absorbNaming_ne _ _ _ _ _ hκ
    · rfl

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {nm : Naming} {st : OState Dt}

/-- **The moved interval has the legs `yf` after the contraction.** -/
theorem M2Run.moved_legs (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h : m2Core r₁ d = some r₂) :
    readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (intervalItems (r₁.m2Fz d)) = R.yf := by
  have h₁ : (r₁.m2Tx d).Normal ∨ r₁.m2Tx d = .equality .nil := by
    rw [hA.m2Tx]; exact R.tx_vertexNormal hu hI
  have h₂ : (r₁.m2Tx' d).Normal ∨ r₁.m2Tx' d = .equality .nil := by
    rw [hA.m2Tx']; exact R.tx'_vertexNormal hu hI
  rw [m2Core_program_eq h, readingLegs_congr_names _ (nm' := m2BaseNaming nm r₁.keyBound (r₁.m2IK d)
    (r₁.m2OldLegs nm d) R.yf R.ys) fun it hit => funext fun s => funext fun i => by
      have hk := intervalItems_key hit
      obtain ⟨g, hg, hkg⟩ := List.mem_flatMap.mp hk
      have hlt : it.key < r₁.keyBound := keys_lt_keyBound (m2Fz_mem_rtrees hg) hkg
      rw [m2Naming_of_ne h₁ h₂ nm R.yf R.ys (by omega)]]
  exact R.moved_renamed hA hu hI.toCore hI₁

end SymPlGH.Paper.Section14Record
