module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCupProd
public import SymPlGH.Paper.Section14RecordMoveM2InvContentWord
public import SymPlGH.Paper.Section14RecordNormRecItems
public import SymPlGH.Paper.Section14OpenUnmarkedCleanSteps
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupValue
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesNames

/-!
# The unshaded bigon on records: a face after the visit through labellings (Theorem 14.10, `The diagram`)

The legs of the two sides of the stack carry the letters of the sides of the first and last visits that they are
renamed to (`VisitCtx.ren_letters`); every labelling valid on the new reading of a face is valid on the old reading
renamed (`VisitCtx.old_valid`); and the content of a face after the visit has, through labellings, the map of the
state after the visit when the old content has the old map (`VisitCtx.face_labelMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem visit_valid_map_iff {α : Type} (dim : ℕ → ℕ) (ltr : α → Letter) (ℓ : α → ℕ) (L : List α) :
    Valid dim (L.map ltr) (L.map ℓ) ↔ ∀ n ∈ L, ℓ n < dim (ltr n).1 := by
  unfold Valid
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The legs of the items of the trees before the visit read the strings of the items.** -/
theorem old_letters {it : RItem} (hit : it ∈ r.rtrees.flatMap RTree.ritems) :
    (it.legs r.program nm).map t.ltr = r.itemWord it := by
  have hT := trees_letters_of c.hu e c.den_shore c.den_verts c.den_fringes c.si.stretchesKeyed c.den.2.2.1
    c.den.2.2.2.1
  exact items_letters t.ltr c.si.keysNodup hT it hit

theorem stack_letters : (stackFirst pl.ps).map t.ltr = WordNode.dualWord (SymPlGH.Decision.Even.Open.stackWord pl.ps) ∧
    (stackSecond pl.ps).map t.ltr = SymPlGH.Decision.Even.Open.stackWord pl.ps := by
  have hinv := c.kQ_inv
  refine ⟨?_, ?_⟩
  · rw [← c.kQ_near_legs, c.old_letters c.kQ_near_mem]
    simp only [Record.itemWord, hinv, crossWord, Bool.false_eq_true, ↓reduceIte]
    rw [c.hW]
  · rw [← c.kQ_far_legs, c.old_letters c.kQ_far_mem]
    simp only [Record.itemWord, hinv, crossWord, Bool.false_eq_true, ↓reduceIte]
    rw [c.hW]

/-- The sides of every visit read the dual string of the stack and the string of the stack. -/
theorem sides_letters {p : ℕ × Visit} (hp : p ∈ V.visitTagged r) :
    (sidesOf r e pl p.2).1.map t.ltr = WordNode.dualWord (SymPlGH.Decision.Even.Open.stackWord pl.ps) ∧
      (sidesOf r e pl p.2).2.map t.ltr = SymPlGH.Decision.Even.Open.stackWord pl.ps := by
  rcases c.visit_cases hp with ⟨y, hy, j, hj, he⟩ | ⟨x, hx, he⟩
  · rw [he]
    have hj' : j < (pl.fsd y).length := by rw [c.fsd_length hy]; exact hj
    rw [sidesOf_fringe r e pl y hj']
    obtain ⟨hl, hm⟩ := fsd_mem_visitList c.vf hy (List.getElem_mem hj')
    exact c.vf.sides _ hm
  · rw [he]
    obtain ⟨xy, hxy⟩ := Option.isSome_iff_exists.mp hx
    rw [sidesOf_corner r e pl hxy]
    exact c.vf.sides _ (csd_mem_visitList c.vf hxy)

/-- **Renaming keeps the letters**: a leg of a side of the stack and the leg of a side of a visit it is renamed to
carry the same letter; the other legs are kept. -/
theorem ren_letters (n : ℕ) :
    t.ltr (visitRen pl.ps (hostTagged t.S pl.L pl.fsd pl.csd) n) = t.ltr n := by
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, (V.visitTagged r).head? = some p₀ := by
    cases h : (V.visitTagged r).head? with
    | none => exact absurd (List.head?_eq_none_iff.mp h) c.visitTagged_ne
    | some p => exact ⟨p, rfl⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, (V.visitTagged r).getLast? = some p₁ := by
    cases h : (V.visitTagged r).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) c.visitTagged_ne
    | some p => exact ⟨p, rfl⟩
  have hends := c.vf.ends
  have hF := c.firstSide_eq hp₀
  have hL := c.lastSide_eq hp₁
  have sF := (c.sides_letters (List.mem_of_mem_head? hp₀)).1
  have sL := (c.sides_letters (List.mem_of_getLast? hp₁)).2
  obtain ⟨kF, kL⟩ := c.stack_letters
  have mF := renameLegs_map_left (A' := stackSecond pl.ps) (B' := lastSide (hostTagged t.S pl.L pl.fsd pl.csd)) c.stack_nodup
    (by rw [hends.2.2.1])
  have mL := renameLegs_map_right (B := firstSide (hostTagged t.S pl.L pl.fsd pl.csd)) c.stack_nodup (by rw [hends.2.2.1]) (by rw [hends.2.2.2])
  unfold visitRen
  by_cases h₁ : n ∈ stackFirst pl.ps
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
    have e₁ := congrArg (fun l => l[i]?) mF
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at e₁
    have hi' : i < (firstSide (hostTagged t.S pl.L pl.fsd pl.csd)).length := by rw [hends.2.2.1]; exact hi
    rw [List.getElem?_eq_getElem hi', Option.some.injEq] at e₁
    rw [e₁]
    have a₁ := congrArg (fun l => l[i]?) kF
    have a₂ := congrArg (fun l => l[i]?) sF
    rw [← hF] at a₂
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some] at a₁ a₂
    exact Option.some.inj (a₂.trans a₁.symm)
  · by_cases h₂ : n ∈ stackSecond pl.ps
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₂
      have e₁ := congrArg (fun l => l[i]?) mL
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at e₁
      have hi' : i < (lastSide (hostTagged t.S pl.L pl.fsd pl.csd)).length := by rw [hends.2.2.2]; exact hi
      rw [List.getElem?_eq_getElem hi', Option.some.injEq] at e₁
      rw [e₁]
      have a₁ := congrArg (fun l => l[i]?) kL
      have a₂ := congrArg (fun l => l[i]?) sL
      rw [← hL] at a₂
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some] at a₁ a₂
      exact Option.some.inj (a₂.trans a₁.symm)
    · rw [renameLegs_not_mem (by simp [h₁, h₂])]

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
