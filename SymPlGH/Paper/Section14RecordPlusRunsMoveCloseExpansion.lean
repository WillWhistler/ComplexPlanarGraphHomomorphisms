module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseForms

/-!
# The closed content has an expansion (proof of Lemma 14.8)

When the string `Y` of the crossing `K₀` has a letter, the content `top` of the face `f₀` has an expansion
(`expansion_top`): otherwise its expansion is the default identity, with no letter, and the first letter of the near
side of `K₀` would lie on a run of the near and the far side only, with no end, against the arcs of the runs. The map
of the form of `top` then has an expansion as well (`expansion_map`): its target is as long as that of `top`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
include H C

theorem tagged_none {i : ℕ}
    (h : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD i none = none) :
    Record.nodeTagged Cat K r₀ i = .identity (Cat.emptyAddr r₀.program, false) := by
  rw [H.tagged0]; unfold Record.nodeTagged; rw [h, H.stub.program]; rfl

theorem runTgt_default (ws : WordProgram) :
    runTgt (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) (Cat.emptyAddr ws, false)) 0 = [] := by
  simp [runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws]

/-- **The content of `f₀` has an expansion when `Y` has a letter.** -/
theorem expansion_top (hr : PlusRunInvW Cat K r₀) (hm : 0 < Record.itemLen Cat r₀ y) :
    ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x := by
  by_contra hne
  have hnone : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none =
      none := by
    cases h : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none with
    | none => rfl
    | some x => exact absurd ⟨x, h⟩ hne
  have htg := H.tagged_none C hnone
  have hT0 : runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ (Record.faceContent r₀ f₀)) 0 = [] := by
    rw [C.isTop, htg]; exact H.runTgt_default C r₀.program
  set m := Record.itemLen Cat r₀ y
  let S : WPos → Prop := fun w => w = .side K₀ 0 0 ∨ w = .side K₀ 1 (m - 1)
  have hcontent : ∀ f x κ c k, Record.WJoin Cat K r₀ (.content f x) (.side κ c k) → κ = K₀ → c < 2 → False := by
    intro f x κ c k hj hκ hc
    obtain ⟨hf, j, b, ht, hs⟩ := hj
    by_cases hf0 : f = f₀
    · subst hf0; rw [hT0] at ht; simp at ht
    · rw [readingSlots_eq] at hs
      have := slot_fresh (fun it hit => C.other f hf0 it (by unfold Record.faceReading at hit; simpa [List.mem_flatten] using hit))
        (List.mem_of_getElem? hs) hκ
      simp only at this; omega
  have hjoin : ∀ u v, Record.WJoin Cat K r₀ u v → (S u ↔ S v) := by
    intro u v h
    cases u with
    | content f x =>
      cases v with
      | content f' x' => simp [S]
      | side κ c k =>
        constructor
        · intro hu; simp [S] at hu
        · rintro (hv | hv)
          · simp only [WPos.side.injEq] at hv; obtain ⟨rfl, rfl, rfl⟩ := hv; exact (hcontent _ _ _ _ _ h rfl (by omega)).elim
          · simp only [WPos.side.injEq] at hv; obtain ⟨rfl, rfl, rfl⟩ := hv; exact (hcontent _ _ _ _ _ h rfl (by omega)).elim
    | side κ c k =>
      cases v with
      | content f' x' => exact h.elim
      | side κ' c' k' =>
        obtain ⟨rfl, h⟩ := h
        rcases h with ⟨p, hp, rfl, rfl, hk, hk'⟩ | ⟨p, d, hp, rfl, rfl, -⟩
        · simp only [S, WPos.side.injEq]
          constructor
          · rintro (⟨rfl, -, rfl⟩ | ⟨-, h1, -⟩)
            · have := H.stub.crossUniq p hp; subst this; right; refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial | omega
            · omega
          · rintro (⟨-, h1, -⟩ | ⟨rfl, -, rfl⟩)
            · omega
            · have := H.stub.crossUniq p hp; subst this; left; refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial | omega
        · simp only [S, WPos.side.injEq]
          constructor
          · rintro (⟨rfl, -, -⟩ | ⟨rfl, -, -⟩) <;> exact (H.stub.noRead p d hp).elim
          · rintro (⟨rfl, -, -⟩ | ⟨rfl, -, -⟩) <;> exact (H.stub.noRead p d hp).elim
  have hlink : ∀ u v, Record.WLinked Cat K r₀ u v → (S u ↔ S v) := by
    intro u v h
    induction h with
    | rel a b hab => exact hjoin a b hab
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hx : Record.WLetter Cat K r₀ (.side K₀ 0 0) := Or.inl ⟨y, H.stub.cross, by omega, hm⟩
  obtain ⟨a, -, -, ha, -, hla, -, -⟩ := hr.arcs _ hx
  have hSa := (hlink _ _ hla).mp (Or.inl rfl)
  rcases hSa with rfl | rfl
  · obtain ⟨p, d, hp, -⟩ := ha; exact H.stub.noRead p d hp
  · obtain ⟨p, d, hp, -⟩ := ha; exact H.stub.noRead p d hp

omit C in
/-- **The map of the form of the closed content has an expansion** when the target of the content has a letter. -/
theorem expansion_map (hfr : Record.FormsRun Cat K r₀) {f : ℕ} (hf : f < r₀.faces.length)
    (htop : Record.faceContent r₀ f = top)
    (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
    (hlen : 0 < (runTgt (Cat.plusProgram r₀.program) (Record.nodeTagged Cat K r₀ top) 0).length) :
    ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD
      ((r₁.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩).map none = some x := by
  cases hfind : r₁.forms.find? fun fm => fm.node == top with
  | none => exact hsome
  | some g₀ =>
    have hg₀ : g₀ ∈ r₀.forms := by rw [← H.stub.forms]; exact List.mem_of_find?_eq_some hfind
    have hn : g₀.node = top := by have := List.find?_some hfind; simpa using this
    obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, Hf⟩ := hfr g₀ hg₀ f hf (by rw [htop, hn])
    by_contra hne
    have hnone : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD g₀.map none =
        none := by
      cases h : (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD g₀.map none with
      | none => rfl
      | some x => exact absurd ⟨x, by simpa using h⟩ hne
    have ht := Hf.tgt
    have hmap : Record.nodeTagged Cat K r₀ g₀.map = .identity (Cat.emptyAddr r₀.program, false) := by
      rw [H.tagged0]; unfold Record.nodeTagged; rw [hnone, H.stub.program]; rfl
    rw [hmap, hn] at ht
    have h0 : runTgt (Cat.plusProgram r₀.program) (CExpr.identity (S := P.R.signature) (Cat.emptyAddr r₀.program, false)) 0
        = [] := by simp [runTgt, lettersAt, portWordAt, Cat.word_emptyAddr r₀.program]
    rw [h0] at ht
    have := congrArg List.length ht
    simp only [List.map_nil, List.length_nil, List.length_map] at this
    omega

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
