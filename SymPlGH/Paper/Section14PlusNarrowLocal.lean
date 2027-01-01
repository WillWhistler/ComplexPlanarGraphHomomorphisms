module

public import SymPlGH.Paper.Section14PlusNarrowExp
public import SymPlGH.Paper.Section14DiscAtomShapes
public import SymPlGH.Paper.Section14PlusDiscFamilyBandIds

/-!
# Short words in the local tensors of the discs of `D⁺` (Lemma 14.36)

The words of the expansion of a compressed expression have lengths read off its syntax (`cxLen`, `expand_len`). The
written-out local tensor of a disc (C1) of `D⁺` is a juxtaposition of identities, cups and local tensors of the four
shapes of the discs (`InPort`, `LocalShape`), and each of these has short words at its coupons, selections and
juxtapositions and short listed words at its leaves (`CNarrow`), with bounds fixed by the catalogue and the ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct (CExpr CToken CompressedExpansion portWordAt OExpr WordProgram Letter Word castSource
  readsOn)

attribute [local instance] Classical.propDecidable

/-! ## The lengths of the words of an expansion -/

section Len

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **The lengths of the source and the target of the expansion** of a compressed expression, read off its syntax. -/
def cxLen : CExpr S → ℕ × ℕ
  | .occ k => ((S.input k).length, (S.output k).length)
  | .read _ => (1, 1)
  | .table _ s t => ((portWordAt ws s).length, (portWordAt ws t).length)
  | .identity w => ((portWordAt ws w).length, (portWordAt ws w).length)
  | .cup w => (0, 2 * (portWordAt ws w).length)
  | .cap w => (2 * (portWordAt ws w).length, 0)
  | .select ls => (ls.length, ls.length)
  | .comp f g => ((cxLen f).1, (cxLen g).2)
  | .tensor f g => ((cxLen f).1 + (cxLen g).1, (cxLen f).2 + (cxLen g).2)

variable (X : CompressedExpansion S)

theorem expand_len : ∀ (c : CExpr S) {u v : List (Fin n)} {e : OExpr S u v} {p : List ℕ},
    CExpr.expandVars X ws c = some (⟨u, v, e⟩, p) → u.length = (cxLen ws c).1 ∧ v.length = (cxLen ws c).2
  | .occ k, u, v, e, p, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨⟨rfl, h2⟩, -⟩ := h
      obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
      exact ⟨rfl, rfl⟩
  | .read a, u, v, e, p, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨⟨rfl, h2⟩, -⟩ := h
      obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
      exact ⟨rfl, rfl⟩
  | .table l s t, u, v, e, p, h => by
      simp only [CExpr.expandVars] at h
      cases ht : X.table l (portWordAt ws s) (portWordAt ws t) with
      | none => rw [ht] at h; simp at h
      | some e' =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
          obtain ⟨⟨rfl, h2⟩, -⟩ := h
          obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
          simp [cxLen]
  | .identity w, u, v, e, p, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨⟨rfl, h2⟩, -⟩ := h
      obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
      simp [cxLen]
  | .cup w, u, v, e, p, h => by
      simp only [CExpr.expandVars] at h
      cases ht : X.cup (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e' =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
          obtain ⟨⟨rfl, h2⟩, -⟩ := h
          obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
          simp [cxLen, WordNode.dualWord]; omega
  | .cap w, u, v, e, p, h => by
      simp only [CExpr.expandVars] at h
      cases ht : X.cap (portWordAt ws w) with
      | none => rw [ht] at h; simp at h
      | some e' =>
          rw [ht] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
          obtain ⟨⟨rfl, h2⟩, -⟩ := h
          obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
          simp [cxLen, WordNode.dualWord]; omega
  | .select ls, u, v, e, p, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
      obtain ⟨⟨rfl, h2⟩, -⟩ := h
      obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
      exact ⟨rfl, rfl⟩
  | .comp f g, u, v, e, p, h => by
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u₁, v₁, e₁⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨v₂, w₂, e₂⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only at h
              split_ifs at h with hvv
              simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
              obtain ⟨⟨rfl, h2⟩, -⟩ := h
              obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
              exact ⟨(expand_len f hf).1, (expand_len g hg).2⟩
  | .tensor f g, u, v, e, p, h => by
      simp only [CExpr.expandVars] at h
      cases hf : CExpr.expandVars X ws f with
      | none => rw [hf] at h; simp at h
      | some rf =>
          obtain ⟨⟨u₁, v₁, e₁⟩, pf⟩ := rf
          cases hg : CExpr.expandVars X ws g with
          | none => rw [hf, hg] at h; simp at h
          | some rg =>
              obtain ⟨⟨u₂, v₂, e₂⟩, pg⟩ := rg
              rw [hf, hg] at h
              simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
              obtain ⟨⟨rfl, h2⟩, -⟩ := h
              obtain ⟨rfl, -⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq h2))
              simp only [cxLen, List.length_append]
              exact ⟨by rw [(expand_len f hf).1, (expand_len g hg).1], by rw [(expand_len f hf).2, (expand_len g hg).2]⟩

variable (Ls : List Letter) (B : ℕ)

/-- The clause of a juxtaposition from the lengths read off the syntax. -/
theorem tensor_clause {N : ℕ} (f g : CExpr S) (h1 : (cxLen ws f).1 + (cxLen ws g).1 ≤ N)
    (h2 : (cxLen ws f).2 + (cxLen ws g).2 ≤ N) :
    ∀ s p, CExpr.expandVars X ws (.tensor f g) = some (s, p) → s.1.length ≤ N ∧ s.2.1.length ≤ N := by
  rintro ⟨u, v, e⟩ p h
  obtain ⟨hu, hv⟩ := expand_len ws X (.tensor f g) h
  exact ⟨hu ▸ h1, hv ▸ h2⟩

end Len

/-! ## The leaves of the catalogue -/

section Cat

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (B : ℕ)

/-- The letters of the catalogue and their duals. -/
def catLs : List Letter := Cat.letters ++ Cat.letters.map fun a => (a.1, !a.2)

variable {Cat}

theorem sp_leaf {a : Letter} (ha : a ∈ Cat.letters) (hB : 1 ≤ B) (b : Bool) :
    (spellCode (catLs Cat) B (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, b))).isSome := by
  cases b
  · refine spellCode_isSome _ _ (fun x hx => ?_) ?_
    · simp only [portWordAt, Bool.false_eq_true, ite_false, Cat.word_leafAddr ws a ha, List.mem_singleton] at hx
      subst hx; exact List.mem_append_left _ ha
    · simp [portWordAt, Cat.word_leafAddr ws a ha, hB]
  · refine spellCode_isSome _ _ (fun x hx => ?_) ?_
    · simp only [portWordAt, ite_true, Cat.word_leafAddr ws a ha, WordNode.dualWord, List.reverse_singleton,
        List.map_singleton, List.mem_singleton] at hx
      subst hx; exact List.mem_append_right _ (List.mem_map_of_mem ha)
    · simp [portWordAt, Cat.word_leafAddr ws a ha, WordNode.dualWord, hB]

theorem sp_empty : (spellCode (catLs Cat) B (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))).isSome :=
  spellCode_isSome _ _ (fun x hx => by simp [portWordAt, Cat.word_emptyAddr ws] at hx)
    (by simp [portWordAt, Cat.word_emptyAddr ws])

theorem len_leaf {a : Letter} (ha : a ∈ Cat.letters) (b : Bool) :
    (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws a, b)).length = 1 := by
  cases b <;> simp [portWordAt, Cat.word_leafAddr ws a ha, WordNode.dualWord]

theorem cLen_idPorts : ∀ w : Word, Cat.Listed w →
    cxLen (S := P.R.signature) (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)) = (w.length, w.length)
  | [], _ => by simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, cxLen, bandIds_empty]
  | [a], h => by simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, cxLen, len_leaf ws (h a (by simp))]
  | a :: b :: w, h => by
      have ih := cLen_idPorts (b :: w) (fun x hx => h x (by simp at hx ⊢; tauto))
      simp only [Section14Composite.leafPorts, List.map_cons] at ih ⊢
      simp only [PlusCatalogue.idPorts, cxLen, len_leaf ws (h a (by simp)), ih, List.length_cons, Prod.mk.injEq]
      constructor <;> omega

theorem cn_idPorts {N : ℕ} (hB : 1 ≤ B) : ∀ w : Word, Cat.Listed w → w.length ≤ N →
    CNarrow (catLs Cat) B P.X N (Cat.plusProgram ws) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w))
  | [], _, _ => by simp only [Section14Composite.leafPorts, List.map_nil, PlusCatalogue.idPorts, CNarrow]; exact sp_empty ws B
  | [a], h, _ => by
      simp only [Section14Composite.leafPorts, List.map_cons, List.map_nil, PlusCatalogue.idPorts, CNarrow]
      exact sp_leaf ws B (h a (by simp)) hB false
  | a :: b :: w, h, hN => by
      have hl : Cat.Listed (b :: w) := fun x hx => h x (by simp at hx ⊢; tauto)
      have ih := cn_idPorts (N := N) hB (b :: w) hl (by simp only [List.length_cons] at hN ⊢; omega)
      have hc := cLen_idPorts ws (b :: w) hl
      simp only [Section14Composite.leafPorts, List.map_cons] at ih hc ⊢
      refine ⟨sp_leaf ws B (h a (by simp)) hB false, ih, tensor_clause _ _ _ _ ?_ ?_⟩ <;>
        simp only [cxLen, len_leaf ws (h a (by simp)), hc, List.length_cons] at hN ⊢ <;> omega

theorem cLen_cupPorts : ∀ w : Word, Cat.Listed w →
    cxLen (S := P.R.signature) (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)) =
      (0, 2 * w.length)
  | [], _ => by simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts, cxLen, bandIds_empty]
  | [a], h => by simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts, cxLen, len_leaf ws (h a (by simp))]
  | a :: b :: w, h => by
      have ih := cLen_cupPorts (b :: w) (fun x hx => h x (by simp at hx ⊢; tauto))
      simp only [Section14Composite.leafPorts, List.map_cons] at ih ⊢
      simp [PlusCatalogue.cupPorts, cxLen, len_leaf ws (h a (by simp)), ih] <;> omega

theorem cn_cupPorts {N : ℕ} (hB : 1 ≤ B) : ∀ w : Word, Cat.Listed w → 2 * w.length ≤ N →
    CNarrow (catLs Cat) B P.X N (Cat.plusProgram ws) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w))
  | [], _, _ => by simp only [Section14Composite.leafPorts, List.map_nil, PlusCatalogue.cupPorts, CNarrow]; exact sp_empty ws B
  | [a], h, _ => by
      simp only [Section14Composite.leafPorts, List.map_cons, List.map_nil, PlusCatalogue.cupPorts, CNarrow]
      exact sp_leaf ws B (h a (by simp)) hB false
  | a :: b :: w, h, hN => by
      have hl : Cat.Listed (b :: w) := fun x hx => h x (by simp at hx ⊢; tauto)
      have ih := cn_cupPorts (N := N) hB (b :: w) hl (by simp only [List.length_cons] at hN ⊢; omega)
      have hc := cLen_cupPorts ws (b :: w) hl
      simp only [Section14Composite.leafPorts, List.map_cons] at ih hc ⊢
      have ha := h a (by simp)
      refine ⟨sp_leaf ws B ha hB false, ⟨sp_leaf ws B ha hB false, ⟨ih, sp_leaf ws B ha hB true,
        tensor_clause _ _ _ _ ?_ ?_⟩, tensor_clause _ _ _ _ ?_ ?_⟩⟩ <;>
        simp only [cxLen, len_leaf ws ha, hc, List.length_cons] at hN ⊢ <;> omega

end Cat

/-! ## Bounded lengths at every node of a compressed expression -/

section Bnd

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram) (M : ℕ)

/-- **Every leaf and every juxtaposition of a compressed expression has lengths at most `M`.** -/
def CBnd : CExpr S → Prop
  | .comp f g => CBnd f ∧ CBnd g
  | .tensor f g => (cxLen ws (.tensor f g)).1 ≤ M ∧ (cxLen ws (.tensor f g)).2 ≤ M ∧ CBnd f ∧ CBnd g
  | c => (cxLen ws c).1 ≤ M ∧ (cxLen ws c).2 ≤ M

variable {ws M}

theorem cBnd_len : ∀ c : CExpr S, CBnd ws M c → (cxLen ws c).1 ≤ M ∧ (cxLen ws c).2 ≤ M
  | .comp f g, h => ⟨(cBnd_len f h.1).1, (cBnd_len g h.2).2⟩
  | .tensor _ _, h => ⟨h.1, h.2.1⟩
  | .occ _, h => h
  | .read _, h => h
  | .table _ _ _, h => h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h
  | .select _, h => h

end Bnd

section CatBnd

variable {P : PlusData} {Cat : PlusCatalogue P} (ws : WordProgram) {M : ℕ}

theorem sp_of (hL : Cat.WordsListed ws) (B : ℕ) (p : ℕ × Bool) (h : (portWordAt (Cat.plusProgram ws) p).length ≤ B) :
    (spellCode (catLs Cat) B (portWordAt (Cat.plusProgram ws) p)).isSome :=
  spellCode_isSome _ _ (fun a ha => List.mem_append_left _ (PlusCatalogue.portWordAt_listed hL p a ha)) h

/-- **Bounded lengths give short words at every node.** -/
theorem cNarrow_of_cBnd (hL : Cat.WordsListed ws) {B N : ℕ} (hM1 : 1 ≤ M) (hMN : M ≤ N) (hMB : M ≤ B) :
    ∀ c : CExpr P.R.signature, CBnd (Cat.plusProgram ws) M c → CNarrow (catLs Cat) B P.X N (Cat.plusProgram ws) c
  | .occ _, h => ⟨h.1.trans hMN, h.2.trans hMN⟩
  | .read _, _ => hM1.trans hMN
  | .table _ s t, h => ⟨sp_of ws hL B s (h.1.trans hMB), sp_of ws hL B t (h.2.trans hMB)⟩
  | .identity w, h => sp_of ws hL B w (h.1.trans hMB)
  | .cup w, h => sp_of ws hL B w (by have := h.2; simp only [cxLen] at this; omega)
  | .cap w, h => sp_of ws hL B w (by have := h.1; simp only [cxLen] at this; omega)
  | .select _, h => ⟨h.1.trans hMN, hM1.trans hMN⟩
  | .comp f g, h => ⟨cNarrow_of_cBnd hL hM1 hMN hMB f h.1, cNarrow_of_cBnd hL hM1 hMN hMB g h.2⟩
  | .tensor f g, h => ⟨cNarrow_of_cBnd hL hM1 hMN hMB f h.2.2.1, cNarrow_of_cBnd hL hM1 hMN hMB g h.2.2.2,
      tensor_clause _ _ _ _ (h.1.trans hMN) (h.2.1.trans hMN)⟩

variable {ws}

theorem cBnd_idPorts (hM1 : 1 ≤ M) : ∀ w : Word, Cat.Listed w → w.length ≤ M →
    CBnd (Cat.plusProgram ws) M (Cat.idPorts ws (Section14Composite.leafPorts Cat ws w))
  | [], _, _ => by simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, CBnd, cxLen, bandIds_empty]
  | [a], h, _ => by simp [Section14Composite.leafPorts, PlusCatalogue.idPorts, CBnd, cxLen, len_leaf ws (h a (by simp)), hM1]
  | a :: b :: w, h, hN => by
      have hl : Cat.Listed (b :: w) := fun x hx => h x (by simp at hx ⊢; tauto)
      have ih := cBnd_idPorts hM1 (b :: w) hl (by simp only [List.length_cons] at hN ⊢; omega)
      have hc := cLen_idPorts ws (b :: w) hl
      simp only [Section14Composite.leafPorts, List.map_cons] at ih hc ⊢
      refine ⟨?_, ?_, ⟨?_, ?_⟩, ih⟩ <;>
        simp only [cxLen, len_leaf ws (h a (by simp)), hc, List.length_cons] at hN ⊢ <;> omega

theorem cBnd_cupPorts (hM1 : 1 ≤ M) : ∀ w : Word, Cat.Listed w → 2 * w.length ≤ M →
    CBnd (Cat.plusProgram ws) M (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w))
  | [], _, _ => by simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts, CBnd, cxLen, bandIds_empty]
  | [a], h, hN => by
      simp only [List.length_singleton] at hN
      simp [Section14Composite.leafPorts, PlusCatalogue.cupPorts, CBnd, cxLen, len_leaf ws (h a (by simp))]; omega
  | a :: b :: w, h, hN => by
      have hl : Cat.Listed (b :: w) := fun x hx => h x (by simp at hx ⊢; tauto)
      have ih := cBnd_cupPorts hM1 (b :: w) hl (by simp only [List.length_cons] at hN ⊢; omega)
      have hc := cLen_cupPorts ws (b :: w) hl
      have ha := h a (by simp)
      simp only [Section14Composite.leafPorts, List.map_cons] at ih hc ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ih, ?_, ?_⟩ <;>
        simp only [cxLen, len_leaf ws ha, hc, List.length_cons] at hN ⊢ <;> omega

end CatBnd

/-! ## The local tensors of the discs -/

section Shapes

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {M : ℕ}

theorem cLen_leg {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg) (o : ℕ) {a : Letter}
    (ha : a ∈ Cat.letters) : cxLen (Cat.plusProgram ws) (lg o a) = (1, 1) := by
  rcases hLF o a with h | h | h <;> rw [h] <;> simp [cxLen, len_leaf ws ha]

theorem cLen_readsAt {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg) :
    ∀ (o : ℕ) (u : Word), Cat.Listed u → cxLen (Cat.plusProgram ws) (Cat.readsAt ws lg o u) = (u.length, u.length)
  | _, [], _ => by simp [PlusCatalogue.readsAt, cxLen, bandIds_empty]
  | o, a :: u, h => by
      have ih := cLen_readsAt hLF (o + 1) u (fun x hx => h x (by simp [hx]))
      simp only [PlusCatalogue.readsAt, cxLen, cLen_leg hLF o (h a (by simp)), ih, List.length_cons, Prod.mk.injEq]
      omega

theorem cBnd_leg {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg) (hM1 : 1 ≤ M) (o : ℕ)
    {a : Letter} (ha : a ∈ Cat.letters) : CBnd (Cat.plusProgram ws) M (lg o a) := by
  rcases hLF o a with h | h | h <;> rw [h] <;> simp [CBnd, cxLen, len_leaf ws ha, hM1]

theorem cBnd_readsAt {lg : ℕ → Letter → CExpr P.R.signature} (hLF : LegForm Cat ws lg) (hM1 : 1 ≤ M) :
    ∀ (o : ℕ) (u : Word), Cat.Listed u → u.length ≤ M → CBnd (Cat.plusProgram ws) M (Cat.readsAt ws lg o u)
  | _, [], _, _ => by simp [PlusCatalogue.readsAt, CBnd, cxLen, bandIds_empty]
  | o, a :: u, h, hN => by
      have hl : Cat.Listed u := fun x hx => h x (by simp [hx])
      have ih := cBnd_readsAt hLF hM1 (o + 1) u hl (by simp only [List.length_cons] at hN; omega)
      have hc := cLen_readsAt hLF (o + 1) u hl
      refine ⟨?_, ?_, cBnd_leg hLF hM1 o (h a (by simp)), ih⟩ <;>
        simp only [cxLen, cLen_leg hLF o (h a (by simp)), hc, List.length_cons] at hN ⊢ <;> omega

theorem cLen_wrapOcc {lg : ℕ → Letter → CExpr P.R.signature} {k : Fin P.R.signature.coupons} {u v : Word}
    (hb : BlockLegsOK Cat ws lg u v) : cxLen (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) = (u.length, v.length) := by
  simp only [PlusCatalogue.wrapOcc, cxLen, cLen_readsAt hb.2.1 _ u hb.2.2.1, cLen_readsAt hb.2.1 _ v hb.2.2.2]

/-- The bound of the words of the coupons. -/
def couponBound (P : PlusData) : ℕ := ∑ k : Fin P.R.signature.coupons,
  ((P.R.signature.input k).length + (P.R.signature.output k).length)

theorem coupon_le (k : Fin P.R.signature.coupons) :
    (P.R.signature.input k).length ≤ couponBound P ∧ (P.R.signature.output k).length ≤ couponBound P := by
  have := Finset.single_le_sum (f := fun k : Fin P.R.signature.coupons =>
    (P.R.signature.input k).length + (P.R.signature.output k).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold couponBound
  constructor <;> omega

theorem cBnd_wrapOcc {lg : ℕ → Letter → CExpr P.R.signature} {k : Fin P.R.signature.coupons} {u v : Word}
    (hb : BlockLegsOK Cat ws lg u v) (hM1 : 1 ≤ M) (hMc : couponBound P ≤ M) (hu : u.length ≤ M)
    (hv : v.length ≤ M) : CBnd (Cat.plusProgram ws) M (Cat.wrapOcc ws lg k u v) :=
  ⟨cBnd_readsAt hb.2.1 hM1 0 u hb.2.2.1 hu, ⟨(coupon_le k).1.trans hMc, (coupon_le k).2.trans hMc⟩,
    cBnd_readsAt hb.2.1 hM1 u.length v hb.2.2.2 hv⟩

theorem listed_colourTwo (s : Bool) : Cat.Listed [Cat.colourLetter s true, Cat.colourLetter s false] := by
  intro a ha; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact Cat.colourLetter_mem _ _

theorem listed_colourOne (s c : Bool) : Cat.Listed [Cat.colourLetter s c] := by
  intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact Cat.colourLetter_mem _ _

/-- **The local tensors of the discs have bounded lengths at every node**, when their words and the words of the
coupons are bounded. -/
theorem cBnd_localShape {a : Section14Composite.Piece P} (hs : LocalShape Cat ws a) (hM : 4 ≤ M) (hMc : couponBound P ≤ M)
    (hlen : (cxLen (Cat.plusProgram ws) a.expr).1 + 2 ≤ M ∧ (cxLen (Cat.plusProgram ws) a.expr).2 + 2 ≤ M) :
    CBnd (Cat.plusProgram ws) M a.expr := by
  have hM1 : 1 ≤ M := by omega
  cases hs with
  | block lg k u v hb =>
      have hc := cLen_wrapOcc (k := k) hb
      rw [hc] at hlen
      exact cBnd_wrapOcc hb hM1 hMc (by omega) (by omega)
  | top s U lg₀ lg₁ lg₂ k₀ k₁ k₂ h₀ h₁ h₂ =>
      have c0 := cLen_wrapOcc (k := k₀) h₀
      have c1 := cLen_wrapOcc (k := k₁) h₁
      have c2 := cLen_wrapOcc (k := k₂) h₂
      have hT := len_leaf ws (Cat.colourLetter_mem s true) false
      have hF := len_leaf ws (Cat.colourLetter_mem s false) false
      simp only [topPiece, cxLen, c0] at hlen
      refine ⟨cBnd_wrapOcc h₀ hM1 hMc (by omega) (by simp; omega), ?_, ?_⟩
      · refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, cBnd_wrapOcc h₁ hM1 hMc (by simp) (by simp; omega), ⟨?_, ?_⟩⟩ <;>
          simp only [cxLen, c1, PlusCatalogue.colourPort, hT, hF, List.length_nil, List.length_cons] <;> omega
      · refine ⟨?_, ?_, ⟨⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, cBnd_wrapOcc h₂ hM1 hMc (by simp; omega) (by simp),
          ⟨?_, ?_⟩⟩⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [cxLen, c2, PlusCatalogue.colourPort, hT, hF, List.length_nil, List.length_cons] <;> omega
  | readCap s k p lg kk hb hp hwl =>
      have ce := cLen_wrapOcc (k := kk) hb
      have hq : Cat.flatAddr ws p < Cat.n1 ws := by
        have := Cat.flatAddr_lt ws p hp
        simp only [PlusCatalogue.n1, PlusCatalogue.n0] at *; omega
      have hY : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, true)).length =
          (Cat.flatW (ws.word p)).length := by
        simp [portWordAt, Cat.word_flatAddr ws p hp, WordNode.dualWord, PlusCatalogue.flatW]
      have hcat : ∀ after : Bool, (portWordAt (Cat.plusProgram ws)
          (Cat.catAddr ws (Cat.flatAddr ws p) true s false after, false)).length = (Cat.flatW (ws.word p)).length + 1 := by
        intro after
        simp only [portWordAt, Bool.false_eq_true, ite_false, Cat.word_catAddr ws _ hq]
        have h1 : ((Cat.plusProgram ws).word (Cat.portNode ws (Cat.flatAddr ws p) true)).length =
            (Cat.flatW (ws.word p)).length := by
          simp [PlusCatalogue.portNode, Cat.word_dualAddr ws _ hq, Cat.word_flatAddr ws p hp, WordNode.dualWord,
            PlusCatalogue.flatW]
        cases after <;> simp [h1]
      have hF := len_leaf ws (Cat.colourLetter_mem s false) false
      have hT := len_leaf ws (Cat.colourLetter_mem s true) false
      simp only [readCapPiece, readPiece, cxLen, ce, PlusCatalogue.crossLeft, List.reverse_singleton, PlusCatalogue.crossLeftRev,
        PlusCatalogue.idPorts, List.reverse_nil, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
        PlusCatalogue.colourPort, hF, hT, hY, hcat, bandIds_empty] at hlen
      refine ⟨⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, cBnd_wrapOcc hb hM1 hMc (by simp; omega) (by rw [hwl, ← hY]; omega),
        ⟨?_, ?_⟩⟩,
        ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
        simp only [readPiece, cxLen, ce, PlusCatalogue.crossLeft, List.reverse_singleton, PlusCatalogue.crossLeftRev,
          PlusCatalogue.idPorts, List.reverse_nil, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
          PlusCatalogue.colourPort, hF, hT, hY, hcat, bandIds_empty, List.length_cons, List.length_nil] <;> omega
  | dupCup s lg kk hb =>
      have ce := cLen_wrapOcc (k := kk) hb
      have hF := len_leaf ws (Cat.colourLetter_mem s false) false
      refine ⟨cBnd_wrapOcc hb hM1 hMc (by simp; omega) (by simp; omega), ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        simp only [dupCupPiece, cxLen, PlusCatalogue.colourPort, hF] <;> omega

end Shapes

/-! ## The local tensor in the port of a disc -/

section Port

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {M : ℕ}

theorem parts_atomsAt : ∀ (t : Term Letter (Section14Composite.Piece P)) (o : ℕ),
    (atomsAt Cat ws t o).map Prod.fst = t.parts
  | .atom _, _ => rfl
  | .ident _, _ => rfl
  | .comp f g, o => by simp [atomsAt, Term.parts, parts_atomsAt f, parts_atomsAt g]
  | .tensor f g, o => by simp [atomsAt, Term.parts, parts_atomsAt f, parts_atomsAt g]

theorem cLen_cupPiece {X : Word} (hX : Cat.Listed X) :
    cxLen (Cat.plusProgram ws) ((plusKinds Cat ws).cup X).expr = (0, 2 * X.length) :=
  cLen_cupPorts ws X hX

/-- **The written-out local tensor in the port of a disc has bounded lengths at every node**, when its local tensors
have the shapes of the discs, its strings are listed and its words are bounded. -/
theorem cBnd_inPort (hM : 4 ≤ M) (hMc : couponBound P ≤ M) :
    ∀ t : Term Letter (Section14Composite.Piece P), InPort (plusKinds Cat ws) t →
      (∀ a ∈ t.parts, (a.kind = .local → LocalShape Cat ws a) ∧ Cat.Listed a.tgt) →
      (∀ w ∈ t.idents, Cat.Listed w) →
      (cxLen (Cat.plusProgram ws) (flatten Cat ws t)).1 + 2 ≤ M →
        (cxLen (Cat.plusProgram ws) (flatten Cat ws t)).2 + 2 ≤ M → CBnd (Cat.plusProgram ws) M (flatten Cat ws t)
  | _, .ident w, _, hid, h1, _ => by
      have hw := hid w (by simp [Term.idents])
      simp only [flatten, cLen_idPorts ws w hw] at h1
      exact cBnd_idPorts (by omega) w hw (by omega)
  | _, .cup X, ha, _, _, h2 => by
      have ht := (ha ((plusKinds Cat ws).cup X) (by simp [Term.parts])).2
      have hX : Cat.Listed X := fun x hx => ht x (by
        show x ∈ X ++ WordNode.dualWord X
        exact List.mem_append_left _ hx)
      simp only [flatten, cLen_cupPiece hX] at h2
      exact cBnd_cupPorts (by omega) X hX (by omega)
  | _, .atom a hloc, ha, _, h1, h2 =>
      cBnd_localShape ((ha a (by simp [Term.parts])).1 hloc) hM hMc ⟨h1, h2⟩
  | _, .tensor (f := f) (g := g) hf hg, ha, hid, h1, h2 => by
      simp only [flatten, cxLen] at h1 h2
      refine ⟨by simp only [cxLen]; omega, by simp only [cxLen]; omega, cBnd_inPort hM hMc f hf
        (fun a h => ha a (by simp [Term.parts, h])) (fun w h => hid w (by simp [Term.idents, h])) (by omega)
        (by omega), cBnd_inPort hM hMc g hg (fun a h => ha a (by simp [Term.parts, h]))
        (fun w h => hid w (by simp [Term.idents, h])) (by omega) (by omega)⟩

end Port

end SymPlGH.Paper.Section14Record
