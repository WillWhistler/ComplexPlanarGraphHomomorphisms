module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeGhosts

/-!
# The unshaded bigon on records: the legs and leaves after the merge (Theorem 14.10)

Dropping the chain of a corner from a record tree drops the legs of the chain and its corner leaf, and keeps the
readout leaves (`legs_dropEq`, `leaves_dropEq`, `readoutLeaves_dropEq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem toCForest_legs_cons (ws : WordProgram) (nm : Naming) (a : RTree) (rest : RForest) :
    ((RTree.equality (.cons a rest)).toCTree ws nm).legs =
      (a.toCTree ws nm).legs ++ ((RTree.equality rest).toCTree ws nm).legs := rfl

theorem collapseR_legs (ws : WordProgram) (nm : Naming) (rest : RForest) :
    (rest.collapseR.toCTree ws nm).legs = ((RTree.equality rest).toCTree ws nm).legs := by
  match rest with
  | .nil => rfl
  | .cons t .nil => simp [RForest.collapseR, RTree.toCTree, RForest.toCForest, CTree.legs, CForest.legs]
  | .cons t (.cons u rr) => rfl

theorem collapseR_leaves (ws : WordProgram) (nm : Naming) (rest : RForest) :
    (rest.collapseR.toCTree ws nm).leaves = ((RTree.equality rest).toCTree ws nm).leaves := by
  match rest with
  | .nil => rfl
  | .cons t .nil => simp [RForest.collapseR, RTree.toCTree, RForest.toCForest, CTree.leaves, CForest.leaves]
  | .cons t (.cons u rr) => rfl

/-- **Dropping the chain drops its legs.** -/
theorem legs_dropEq (ws : WordProgram) (nm : Naming) {k : ℕ} {body Ar : RTree} {rest : RForest}
    (hAr : Ar.chainTo k = true) (hbody : body = .equality (.cons Ar rest) ∨ body = Ar) :
    (body.toCTree ws nm).legs = (Ar.toCTree ws nm).legs ++ ((body.dropEq k).toCTree ws nm).legs ∧
      (body.toCTree ws nm).leaves = (Ar.toCTree ws nm).leaves ++ ((body.dropEq k).toCTree ws nm).leaves := by
  rcases hbody with rfl | rfl
  · simp only [RTree.dropEq, hAr, ite_true]
    exact ⟨by rw [collapseR_legs]; rfl, by rw [collapseR_leaves]; rfl⟩
  · rw [RTree.dropEq_chain hAr]
    simp [RTree.toCTree, RForest.toCForest, CTree.legs, CForest.legs, CTree.leaves, CForest.leaves]

/-- The legs and leaves below the root crossing. -/
theorem legs_wrapRoot (ws : WordProgram) (nm : Naming) (ρ : Option (ℕ × ℕ × Bool)) {t t' : CTree}
    {u u' : RTree} (hu : u.toCTree ws nm = t) (hu' : u'.toCTree ws nm = t') (A : List ℕ)
    (hl : t.legs.Perm (A ++ t'.legs)) :
    ((wrapRoot ρ u).toCTree ws nm).legs.Perm (A ++ ((wrapRoot ρ u').toCTree ws nm).legs) := by
  cases ρ with
  | none => simpa [wrapRoot, hu, hu'] using hl
  | some x =>
      simp only [wrapRoot, RTree.toCTree, CTree.legs, hu, hu']
      refine List.perm_iff_count.mpr fun n => ?_
      have := hl.count_eq n
      simp only [List.count_append] at this ⊢
      omega

theorem leaves_wrapRoot (ws : WordProgram) (nm : Naming) (ρ : Option (ℕ × ℕ × Bool)) (u : RTree) :
    ((wrapRoot ρ u).toCTree ws nm).leaves = (u.toCTree ws nm).leaves := by
  cases ρ with
  | none => rfl
  | some x => rfl

mutual
theorem RTree.readoutLeaves_collapse : ∀ rest : RForest, rest.collapseR.readoutLeaves = rest.readoutLeaves
  | .nil => rfl
  | .cons t .nil => by simp [RForest.collapseR, RForest.readoutLeaves]
  | .cons t (.cons u rr) => rfl
end

/-- **Dropping the chain keeps the readout leaves.** -/
theorem readoutLeaves_dropEq {k : ℕ} {body Ar : RTree} {rest : RForest} (hAr : Ar.chainTo k = true)
    (hbody : body = .equality (.cons Ar rest) ∨ body = Ar) : (body.dropEq k).readoutLeaves = body.readoutLeaves := by
  rcases RTree.chainTo_shape hAr with rfl | ⟨κ, p, i, rfl⟩ <;> rcases hbody with rfl | rfl <;>
    simp [RTree.dropEq, RTree.chainTo, RTree.readoutLeaves, RForest.readoutLeaves, RTree.readoutLeaves_collapse]

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-- **The chain of the record stands for the chain of the state**: below a record tree with the structure of the
cleaned COPY vertex whose first child is the chain `A`, the record chain has the structure of the cleaned `A`. -/
theorem merged_chain {ws : WordProgram} {nm : Naming} {k : ℕ} {A : CTree} {Tg : CForest} {body Ar : RTree}
    {rest : RForest} (hAr : Ar.chainTo k = true) (hbody : body = .equality (.cons Ar rest) ∨ body = Ar)
    (hA : ∀ inner, A.clean ≠ .copy inner)
    (h : CTree.Merged (body.toCTree ws nm) (CTree.copy (.cons A Tg)).clean) :
    CTree.Merged (Ar.toCTree ws nm) A.clean := by
  have hAe : A.clean.isEmptyCopy = false := by
    cases hc : A.clean with
    | copy cs => exact absurd hc (hA cs)
    | _ => rfl
  have hX : (CTree.copy (.cons A Tg)).clean = (CForest.cons A.clean Tg.clean).collapse := by
    rw [CTree.clean_copy]
    simp only [CForest.clean, hAe, Bool.false_eq_true, if_false]
  rw [hX] at h
  rcases hbody with rfl | rfl
  · simp only [RTree.toCTree, RForest.toCForest] at h
    obtain ⟨CS, hCS, hmf⟩ := merged_copy_inv h
    match hT : Tg.clean, hCS with
    | .nil, hCS =>
        simp only [CForest.collapse] at hCS
        exact absurd hCS (hA _)
    | .cons U TS, hCS =>
        have hCS' : CS = .cons A.clean (.cons U TS) := by
          simp only [CForest.collapse] at hCS
          exact (CTree.copy.inj hCS).symm
        subst hCS'
        generalize ha : CForest.cons (Ar.toCTree ws nm) (rest.toCForest ws nm) = cs at hmf
        generalize hb : CForest.cons A.clean (CForest.cons U TS) = CS at hmf
        cases hmf with
        | nil => cases ha
        | cons _ _ _ _ h₁ _ => cases ha; cases hb; exact h₁
        | splice _ inner _ _ _ =>
          simp only [CForest.cons.injEq] at hb
          exact absurd hb.1 (hA inner)
  · match hT : Tg.clean, h with
    | .nil, h => simpa [CForest.collapse] using h
    | .cons U TS, h =>
        simp only [CForest.collapse] at h
        exact (merged_chain_not_copy hAr h).elim

/-- The record chain has the legs of the state chain. -/
theorem legs_chain {ws : WordProgram} {nm : Naming} {Ar : RTree} {A : CTree} (h : CTree.Merged (Ar.toCTree ws nm) A.clean)
    (Kt : OpenKit) : (Ar.toCTree ws nm).legs = A.legs := by
  have := (CTree.Merged.agrees Kt false h).1
  rw [CTree.legs_eq_items, CTree.legs_eq_items, ← this, CTree.items_clean]

/-- Below the root crossing: the record body has the structure of the cleaned COPY vertex of the state. -/
theorem merged_body_of_root {ws : WordProgram} {nm : Naming} {ρ : Option (ℕ × ℕ × Bool)} {W : Word}
    {a b : List ℕ} {C : CTree} {body : RTree} (hroot : MergeRootOK ws nm ρ W a b)
    (hC : ∀ {W' : Word} {a' b' : List ℕ} {c : CTree}, C.clean = .strip W' a' b' c → ¬ (W' = [] ∧ a' = [] ∧ b' = []))
    (h : CTree.Merged ((wrapRoot ρ body).toCTree ws nm) (CTree.strip W a b C).clean) :
    CTree.Merged (body.toCTree ws nm) C.clean := by
  cases ρ with
  | none =>
      obtain ⟨rfl, rfl, rfl⟩ := hroot
      simpa [wrapRoot, CTree.clean] using h
  | some x =>
      obtain ⟨hW, ha, hb, hne⟩ := hroot
      simp only [wrapRoot, RTree.toCTree, hW, ha, hb] at h
      rw [CTree.clean_strip _ hne] at h
      obtain ⟨P, C', e, eW, -, -, hP, hs, hm⟩ := merged_strip_inv h
      obtain ⟨⟨W₁, a₁, b₁⟩, P', rfl⟩ : ∃ y P', P = y :: P' := by
        cases P with
        | nil => exact absurd rfl hP
        | cons y P' => exact ⟨y, P', rfl⟩
      simp only [stackOn, CTree.strip.injEq] at e
      obtain ⟨rfl, rfl, rfl, e⟩ := e
      cases P' with
      | nil => simpa [stackOn] using (e ▸ hm)
      | cons y P'' =>
          exfalso
          obtain ⟨W₂, a₂, b₂⟩ := y
          have hw : stackWord ((W₂, a₂, b₂) :: P'') ++ W = W := by simpa [stackWord] using eW.symm
          have hW₂ : W₂ = [] := by
            have := congrArg List.length hw
            simp [stackWord] at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          obtain ⟨h₁, h₂⟩ := hs (W₂, a₂, b₂) (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hW₂] at h₁ h₂
          simp only [stackOn] at e
          exact hC e ⟨hW₂, List.eq_nil_of_length_eq_zero h₁, List.eq_nil_of_length_eq_zero h₂⟩

/-- **The legs and leaves of the tree of the vertex of the deleted `P`**: those after the merge with the legs of the
chain of `P` and its corner leaf. -/
theorem legs_dropX (Kt : OpenKit) {ws : WordProgram} {nm : Naming} {ρ : Option (ℕ × ℕ × Bool)} {W : Word}
    {a b : List ℕ} {A : CTree} {Tg : CForest} {k : ℕ} {body Ar : RTree} {rest : RForest}
    (hroot : MergeRootOK ws nm ρ W a b) (hAr : Ar.chainTo k = true)
    (hbody : body = .equality (.cons Ar rest) ∨ body = Ar) (hA : ∀ inner, A.clean ≠ .copy inner)
    (h : CTree.Merged ((wrapRoot ρ body).toCTree ws nm) (CTree.strip W a b (.copy (.cons A Tg))).clean) :
    ((wrapRoot ρ body).toCTree ws nm).legs.Perm (A.legs ++ ((wrapRoot ρ (body.dropEq k)).toCTree ws nm).legs) ∧
      ((wrapRoot ρ body).toCTree ws nm).leaves = (Ar.toCTree ws nm).leaves ++
        ((wrapRoot ρ (body.dropEq k)).toCTree ws nm).leaves := by
  have hb := merged_body_of_root hroot (fun e => CTree.clean_strip_ne _ e) h
  have hc := merged_chain hAr hbody hA hb
  obtain ⟨l₁, l₂⟩ := legs_dropEq ws nm hAr hbody
  refine ⟨legs_wrapRoot ws nm ρ rfl rfl A.legs ?_, ?_⟩
  · rw [l₁, legs_chain hc Kt]
  · rw [leaves_wrapRoot, leaves_wrapRoot, l₂]

end SymPlGH.Paper.Section14Record
