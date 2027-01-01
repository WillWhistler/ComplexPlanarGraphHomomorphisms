module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesDisk
public import SymPlGH.Paper.Section14RecordMoveWBTermVacShape
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesSplit

/-!
# The unshaded bigon on records: the legs of the disk after the vacuum step (Theorem 14.10, `The content`)

The disk of the record has two darts, `p = φ i` and `q`. After the step the entry of `p` reads its old legs and then
`a₁` (the near side of the crossing above the leaf of `Q` gains `a₁`), and the entry of `q` is kept. So the reading of
the disk is its old reading followed by `a₁` (`vac_disk_legs`), when the entry of `q` is read first or holds no leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

section DiskLegs

variable {r : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}

/-- **The entries of the two darts of the disk after the step**: the entry of `φ i` gains `a₁` at its end, the other is
kept. -/
theorem vac_disk_entry_legs (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length) {p q : ℕ} (hp : p = r.graph.vacPhi i)
    (hpq : p ≠ q) {Ep Eq : List RItem} {c : ℕ} {L : List ℕ} (hL : L = [p, q] ∨ L = [q, p])
    (hold : ∀ it ∈ Ep ++ Eq, VacOld r it) (hbey : r.graph.vacBeyond i ≠ p ∧ r.graph.vacBeyond i ≠ q)
    (hcross : ∀ κ pp inv, r.vacCross i = some (κ, pp, inv) →
      (∃ E₀, Ep = E₀ ++ [⟨κ, some false, pp⟩] ∧ ∀ it ∈ E₀, it.key ≠ κ) ∧ ∀ it ∈ Eq, it.key ≠ κ)
    {f : List ℕ × List (List RItem) × ℕ}
    (hf : f = (L, (if L = [p, q] then [Ep, Eq] else [Eq, Ep]), c)) :
    readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (Record.faceReading (f.1, (r.vacFaceOf i f).2.1, c)) =
      if L = [p, q] then readingLegs r.program nm Eq ++ (readingLegs r.program nm Ep ++ [a₁])
      else (readingLegs r.program nm Ep ++ [a₁]) ++ readingLegs r.program nm Eq := by
  have holdp : ∀ it ∈ Ep, VacOld r it := fun it h => hold it (List.mem_append_left _ h)
  have holdq : ∀ it ∈ Eq, VacOld r it := fun it h => hold it (List.mem_append_right _ h)
  -- the new entries
  have hnew : ∃ Ep' Eq' : List RItem, (r.vacFaceOf i f).2.1 = (if L = [p, q] then [Ep', Eq'] else [Eq', Ep']) ∧
      readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) Ep' = readingLegs r.program nm Ep ++ [a₁] ∧
      readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂) Eq' = readingLegs r.program nm Eq := by
    rcases hcx : r.vacCross i with _ | ⟨κ, pp, inv⟩
    · rw [vacFaceOf_none hcx]
      refine ⟨Ep ++ [⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩], Eq, ?_,
        vac_readingLegs_snoc_near hcx holdp, vac_readingLegs_old holdq⟩
      have hb : r.graph.vacBeyond i ∉ f.1 := by
        rw [hf]; rcases hL with rfl | rfl <;> simp [hbey.1, hbey.2]
      have hph : r.graph.vacPhi i ∈ f.1 := by rw [hf, ← hp]; rcases hL with rfl | rfl <;> simp
      unfold vacInsert
      simp only [hph, ↓reduceIte]
      rw [if_neg (by simpa using hb)]
      rw [hf]
      rcases hL with rfl | rfl
      · simp [← hp]
      · simp [← hp, show ¬ ([q, p] = [p, q]) by simp [hpq]]
        rw [List.idxOf_cons_ne _ (Ne.symm hpq)]
        simp
    · rw [vacFaceOf_some hcx]
      obtain ⟨⟨E₀, hE₀, hκ₀⟩, hκq⟩ := hcross κ pp inv hcx
      have hpp : pp < r.program.length := hcr _ (by rw [hcx]; rfl)
      refine ⟨Ep.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))),
        Eq.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))), ?_, ?_, ?_⟩
      · rw [hf]; split_ifs <;> rfl
      · have hκ : ∀ it ∈ Ep, it.key = κ → it = ⟨κ, some false, pp⟩ ∨ it = ⟨κ, some true, pp⟩ := by
          intro it hit hk
          rw [hE₀] at hit
          rcases List.mem_append.mp hit with h | h
          · exact absurd hk (hκ₀ it h)
          · left; simpa using h
        rw [vac_readingLegs_rename hcx hpp holdp hκ, hE₀, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, ↓reduceIte, List.append_nil]
        rw [show (E₀.flatMap fun it => if it.key = κ then
            (if it.side = some false then it.legs r.program nm ++ [a₁] else [a₂] ++ it.legs r.program nm)
            else it.legs r.program nm) = E₀.flatMap fun it => it.legs r.program nm from
          List.flatMap_congr fun it hit => by simp [hκ₀ it hit]]
        simp [readingLegs, List.flatMap_append, List.append_assoc]
      · have hκ : ∀ it ∈ Eq, it.key = κ → it = ⟨κ, some false, pp⟩ ∨ it = ⟨κ, some true, pp⟩ :=
          fun it hit hk => absurd hk (hκq it hit)
        rw [vac_readingLegs_rename hcx hpp holdq hκ]
        exact List.flatMap_congr fun it hit => by simp [hκq it hit]
  obtain ⟨Ep', Eq', he, h₁, h₂⟩ := hnew
  rw [he]
  split_ifs <;> simp [Record.faceReading, vac_readingLegs_app, h₁, h₂]

/-- **The face beyond after the step**: its reading reads the legs of the first part of `vacSplit`, then `a₂`, then
the legs of the second part; its old reading reads the two parts. -/
theorem vac_beyond_legs (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length)
    (hfj : r.vacFaceIdx (r.graph.vacKb i) < r.faces.length)
    (hold : ∀ it ∈ (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).2.1.flatten, VacOld r it)
    (hcross : ∀ κ pp inv, r.vacCross i = some (κ, pp, inv) → ∃ A B,
      Record.faceReading (r.faces[r.vacFaceIdx (r.graph.vacKb i)]) = A ++ ⟨κ, some true, pp⟩ :: B ∧
        (∀ it ∈ A, it.key ≠ κ) ∧ ∀ it ∈ B, it.key ≠ κ)
    (hnone : r.vacCross i = none → r.graph.vacPhi i ∉ (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1 ∧
      r.graph.vacBeyond i ∈ (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1 ∧
      (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).2.1.length = (r.faces[r.vacFaceIdx (r.graph.vacKb i)]).1.length) :
    readingLegs (r.vacTrees i M).program (vacNm r nm i a₁ a₂)
        (Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0))) =
      readingLegs r.program nm (r.vacSplit i M).1 ++ a₂ :: readingLegs r.program nm (r.vacSplit i M).2 ∧
    readingLegs r.program nm (Record.faceReading (r.faces[r.vacFaceIdx (r.graph.vacKb i)])) =
      readingLegs r.program nm (r.vacSplit i M).1 ++ readingLegs r.program nm (r.vacSplit i M).2 := by
  have hmemR : ∀ it ∈ Record.faceReading (r.faces[r.vacFaceIdx (r.graph.vacKb i)]), VacOld r it := fun it hit => by
    unfold Record.faceReading at hit
    obtain ⟨E, hE, hit⟩ := List.mem_flatten.mp hit
    exact hold it (List.mem_flatten.mpr ⟨E, List.mem_reverse.mp hE, hit⟩)
  have hgetD : r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0) = r.faces[r.vacFaceIdx (r.graph.vacKb i)] :=
    List.getD_eq_getElem _ _ hfj
  rcases hcx : r.vacCross i with _ | ⟨κ, pp, inv⟩
  · obtain ⟨hφ, hvb, hlen⟩ := hnone hcx
    obtain ⟨A, B, h₁, h₂, h₃⟩ := vacSplit_none (M := M) hcx hfj hφ hvb hlen (fun it hit => (hmemR it hit).1)
    rw [h₂, h₃, h₁]
    have hA : ∀ it ∈ A, VacOld r it := fun it h => hmemR it (by rw [h₁]; exact List.mem_append_left _ h)
    have hB : ∀ it ∈ B, VacOld r it := fun it h => hmemR it (by rw [h₁]; exact List.mem_append_right _ h)
    refine ⟨?_, vac_readingLegs_app _ _ _ _⟩
    rw [show A ++ (⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ : RItem) :: B =
      A ++ [⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩] ++ B by simp,
      vac_readingLegs_app, vac_readingLegs_app, vac_readingLegs_old hA, vac_readingLegs_old hB]
    simp [readingLegs, vac_legs_far_none hcx]
  · obtain ⟨A, B, hrd, hA, hB⟩ := hcross κ pp inv hcx
    have hpp : pp < r.program.length := hcr _ (by rw [hcx]; rfl)
    have hAo : ∀ it ∈ A, VacOld r it := fun it h => hmemR it (by rw [hrd]; exact List.mem_append_left _ h)
    have hBo : ∀ it ∈ B, VacOld r it := fun it h => hmemR it (by rw [hrd]; simp [h])
    obtain ⟨h₂, h₃⟩ := vacSplit_cross (M := M) hcx (by rw [hgetD]; exact hrd)
      (fun it h => ⟨hA it h, (hAo it h).1⟩) hB
    rw [h₂, h₃, hrd]
    refine ⟨?_, by rw [vac_readingLegs_app]⟩
    rw [show A ++ (⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩ : RItem) :: B =
      A ++ [⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩] ++ B by simp,
      vac_readingLegs_app, vac_readingLegs_app, vac_readingLegs_old hAo, vac_readingLegs_old hBo]
    have hfar := vac_legs_far (M := M) (nm := nm) (a₁ := a₁) (a₂ := a₂) hcx hpp
    simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfar ⊢
    rw [hfar]
    simp [List.append_assoc]

end DiskLegs

end SymPlGH.Paper.Section14Record
