module

public import SymPlGH.Even.Direct.RecipeAnchorsAtoms

/-!
# Anchored recipes over their spellings

Lemma 14.34 (an owner recipe may
read one address at several occurrences).

An owner recipe may read one word at several occurrences, which then carry distinct strands; the strands of the
recipe are those of a spelling reading distinct addresses with the same words (`Expr.WordsRel`). A recipe is anchored
or fed when every such spelling is (`Expr.AnchoredRecipe`, `Expr.FedRecipe`). These notions compose along composites
and tensor products as their spellings do (`Expr.anchoredRecipe_comp`, `Expr.fedRecipe_comp`, …), hold at the atoms
(`Expr.fedRecipe_coupon_occ`, …), and pass to every program agreeing at the addresses of the recipe
(`Expr.AnchoredRecipe.of_agree`), the program being persistent (Lemma 14.23).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)
  (tl : ℕ)

/-- **The strands from the places of the source reach starts or places of the boundary**, and no occurrence reads an
input letter. -/
def SrcOK (r : SymPlGH.Record.Direct.Expr) : Prop :=
  (∀ e, ¬ OccIn ws listOne r e) ∧
    ∀ s ∈ srcEnds ws r, OffRails ws listOne tsrc rail r s → ∀ x, joinPartner ws listOne tsrc r x = none →
      EndLinked ws listOne tsrc r s x → x ≠ s → AnchorEnd ws listOne tl r x ∨ x ∈ srcEnds ws r ∨ x ∈ tgtEnds ws r

/-- **A fed recipe**: every spelling reading distinct addresses, typed, whose tables continue every letter once and
continue their letters, is fed. -/
def FedRecipe (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ ws' r', WordsRel ws ws' r r' → r'.addresses.Nodup → r'.TablesOnce ws' listOne tsrc → r'.Typed ws' →
    TablesContinue ws' listOne tsrc r' → Fed ws' listOne tsrc rail tl r'

/-- The strands from the places of the source of every spelling reach starts or places of the boundary. -/
def SrcOKRecipe (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ ws' r', WordsRel ws ws' r r' → r'.addresses.Nodup → r'.TablesOnce ws' listOne tsrc → r'.Typed ws' →
    TablesContinue ws' listOne tsrc r' → SrcOK ws' listOne tsrc rail tl r'

variable {ws listOne tsrc rail tl}

/-! ## The spellings -/

/-- A spelling of a composite is a composite of spellings. -/
theorem wordsRel_comp {f g r' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (.comp f g) r') : ∃ f' g', r' = .comp f' g' ∧ WordsRel ws ws' f f' ∧ WordsRel ws ws' g g' := by
  cases r' <;> simp only [WordsRel] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

/-- A spelling of a tensor is a tensor of spellings. -/
theorem wordsRel_tensor {f g r' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (.tensor f g) r') :
    ∃ f' g', r' = .tensor f' g' ∧ WordsRel ws ws' f f' ∧ WordsRel ws ws' g g' := by
  cases r' <;> simp only [WordsRel] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

/-- A spelling of a coupon is the same coupon on addresses with the same words. -/
theorem wordsRel_coupon {l s t : ℕ} {r' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (.coupon l s t) r') :
    ∃ s' t', r' = .coupon l s' t' ∧ ws'.word s' = ws.word s ∧ ws'.word t' = ws.word t := by
  cases r' <;> simp only [WordsRel] at h
  obtain ⟨rfl, h1, h2⟩ := h
  exact ⟨_, _, rfl, h1, h2⟩

/-- A spelling of an identity is an identity on an address with the same word. -/
theorem wordsRel_identity {w : ℕ} {r' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (.identity w) r') : ∃ w', r' = .identity w' ∧ ws'.word w' = ws.word w := by
  cases r' <;> simp only [WordsRel] at h
  exact ⟨_, rfl, h⟩

/-- A spelling of a cup is a cup on an address with the same word. -/
theorem wordsRel_cup {w : ℕ} {r' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (.cup w) r') : ∃ w', r' = .cup w' ∧ ws'.word w' = ws.word w := by
  cases r' <;> simp only [WordsRel] at h
  exact ⟨_, rfl, h⟩

/-- A spelling of a cap is a cap on an address with the same word. -/
theorem wordsRel_cap {w : ℕ} {r' : SymPlGH.Record.Direct.Expr} {ws' : WordProgram}
    (h : WordsRel ws ws' (.cap w) r') : ∃ w', r' = .cap w' ∧ ws'.word w' = ws.word w := by
  cases r' <;> simp only [WordsRel] at h
  exact ⟨_, rfl, h⟩

/-- **A spelling of a spelling is a spelling.** -/
theorem WordsRel.trans {ws' ws'' : WordProgram} :
    ∀ {r r' r'' : SymPlGH.Record.Direct.Expr}, WordsRel ws ws' r r' → WordsRel ws' ws'' r' r'' → WordsRel ws ws'' r r''
  | .coupon _ _ _, .coupon _ _ _, .coupon _ _ _, h, h' => ⟨h.1.trans h'.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩
  | .identity _, .identity _, .identity _, h, h' => Eq.trans h' h
  | .cup _, .cup _, .cup _, h, h' => Eq.trans h' h
  | .cap _, .cap _, .cap _, h, h' => Eq.trans h' h
  | .comp _ _, .comp _ _, .comp _ _, h, h' => ⟨WordsRel.trans h.1 h'.1, WordsRel.trans h.2 h'.2⟩
  | .tensor _ _, .tensor _ _, .tensor _ _, h, h' => ⟨WordsRel.trans h.1 h'.1, WordsRel.trans h.2 h'.2⟩

/-- A program agreeing at the addresses of a recipe reads the recipe as a spelling of it. -/
theorem wordsRel_of_agree {ws' : WordProgram} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ a ∈ r.addresses, ws'.word a = ws.word a) → WordsRel ws ws' r r
  | .coupon _ s t, h => ⟨rfl, h s (by simp [addresses]), h t (by simp [addresses])⟩
  | .identity w, h => h w (by simp [addresses])
  | .cup w, h => h w (by simp [addresses])
  | .cap w, h => h w (by simp [addresses])
  | .comp f g, h => ⟨wordsRel_of_agree f fun a ha => h a (List.mem_append_left _ ha),
      wordsRel_of_agree g fun a ha => h a (List.mem_append_right _ ha)⟩
  | .tensor f g, h => ⟨wordsRel_of_agree f fun a ha => h a (List.mem_append_left _ ha),
      wordsRel_of_agree g fun a ha => h a (List.mem_append_right _ ha)⟩

/-- **An anchored recipe stays anchored in every program agreeing at its addresses** (Lemma 14.23: the program is
persistent). -/
theorem AnchoredRecipe.of_agree {r : SymPlGH.Record.Direct.Expr} {ws₁ : WordProgram}
    (h : AnchoredRecipe ws listOne tsrc rail tl r) (hagree : ∀ a ∈ r.addresses, ws₁.word a = ws.word a) :
    AnchoredRecipe ws₁ listOne tsrc rail tl r := fun ws' r' hr' =>
  h ws' r' ((wordsRel_of_agree r hagree).trans hr')

/-- An anchored recipe stays anchored when words are appended to its program. -/
theorem AnchoredRecipe.append {r : SymPlGH.Record.Direct.Expr} (h : AnchoredRecipe ws listOne tsrc rail tl r)
    (hin : r.Within ws.length) (more : WordProgram) : AnchoredRecipe (ws ++ more) listOne tsrc rail tl r :=
  h.of_agree fun a ha => WordProgram.word_append ws more (Expr.addresses_lt r hin a ha)

/-- A fed recipe is anchored. -/
theorem FedRecipe.anchored_recipe {r : SymPlGH.Record.Direct.Expr} (h : FedRecipe ws listOne tsrc rail tl r) :
    AnchoredRecipe ws listOne tsrc rail tl r := fun ws' r' h₁ h₂ h₃ h₄ h₅ => (h ws' r' h₁ h₂ h₃ h₄ h₅).anchored_on

/-- **A spelling reads the words of the recipe at its source and its target.** -/
theorem wordsRel_src_tgt {ws' : WordProgram} :
    ∀ {r r' : SymPlGH.Record.Direct.Expr}, WordsRel ws ws' r r' → r'.src ws' = r.src ws ∧ r'.tgt ws' = r.tgt ws
  | .coupon _ _ _, .coupon _ _ _, h => ⟨h.2.1, h.2.2⟩
  | .identity _, .identity _, h => ⟨h, h⟩
  | .cup _, .cup _, h => ⟨rfl, by simp only [Expr.tgt]; rw [show _ = _ from h]⟩
  | .cap _, .cap _, h => ⟨by simp only [Expr.src]; rw [show _ = _ from h], rfl⟩
  | .comp _ _, .comp _ _, h => ⟨(wordsRel_src_tgt h.1).1, (wordsRel_src_tgt h.2).2⟩
  | .tensor _ _, .tensor _ _, h => ⟨by simp only [Expr.src, (wordsRel_src_tgt h.1).1, (wordsRel_src_tgt h.2).1],
      by simp only [Expr.tgt, (wordsRel_src_tgt h.1).2, (wordsRel_src_tgt h.2).2]⟩

/-- The occurrences of a recipe read the empty word at their sources. -/
def OccEmpty (ws : WordProgram) (listOne : ℕ → Bool) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ c ∈ recipeTriples r, listOne c.1 = false → ws.word c.2.1 = []

/-- **The occurrences of a spelling read the empty word** when those of the recipe do. -/
theorem OccEmpty.of_wordsRel {ws' : WordProgram} :
    ∀ {r r' : SymPlGH.Record.Direct.Expr}, WordsRel ws ws' r r' → OccEmpty ws listOne r → OccEmpty ws' listOne r'
  | .coupon l s t, .coupon l' s' t', h, ho => by
      obtain ⟨rfl, hs, -⟩ := h
      intro c hc hl
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      rw [hs]
      exact ho (l, s, t) (by simp [recipeTriples]) hl
  | .identity _, .identity _, _, _ => fun c hc => by simp [recipeTriples] at hc
  | .cup _, .cup _, _, _ => fun c hc => by simp [recipeTriples] at hc
  | .cap _, .cap _, _, _ => fun c hc => by simp [recipeTriples] at hc
  | .comp f g, .comp f' g', h, ho => by
      have hf := OccEmpty.of_wordsRel h.1 fun c hc => ho c (List.mem_append_left _ hc)
      have hg := OccEmpty.of_wordsRel h.2 fun c hc => ho c (List.mem_append_right _ hc)
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hf c hc
      · exact hg c hc
  | .tensor f g, .tensor f' g', h, ho => by
      have hf := OccEmpty.of_wordsRel h.1 fun c hc => ho c (List.mem_append_left _ hc)
      have hg := OccEmpty.of_wordsRel h.2 fun c hc => ho c (List.mem_append_right _ hc)
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hf c hc
      · exact hg c hc

/-! ## Composites and tensor products of spellings -/

/-- A composite of a fed recipe with an anchored recipe is anchored. -/
theorem anchoredRecipe_comp {f g : SymPlGH.Record.Direct.Expr} (hf : FedRecipe ws listOne tsrc rail tl f)
    (hg : AnchoredRecipe ws listOne tsrc rail tl g) : AnchoredRecipe ws listOne tsrc rail tl (.comp f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_comp hr
  exact anchoredOn_comp hnd hT hTy hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' (List.nodup_append.mp hnd).2.1 hT.2 hTy.2.1 hC.2)

/-- A composite of fed recipes is fed. -/
theorem fedRecipe_comp {f g : SymPlGH.Record.Direct.Expr} (hf : FedRecipe ws listOne tsrc rail tl f)
    (hg : FedRecipe ws listOne tsrc rail tl g) : FedRecipe ws listOne tsrc rail tl (.comp f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_comp hr
  exact fed_comp hnd hT hTy hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' (List.nodup_append.mp hnd).2.1 hT.2 hTy.2.1 hC.2)

/-- A composite of anchored recipes is anchored when the composite has sources in order. -/
theorem anchoredRecipe_comp_src {f g : SymPlGH.Record.Direct.Expr} (hf : AnchoredRecipe ws listOne tsrc rail tl f)
    (hg : AnchoredRecipe ws listOne tsrc rail tl g) (hs : SrcOKRecipe ws listOne tsrc rail tl g) :
    AnchoredRecipe ws listOne tsrc rail tl (.comp f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_comp hr
  have hng := (List.nodup_append.mp hnd).2.1
  obtain ⟨hocc, hsrc⟩ := hs ws' g' hg' hng hT.2 hTy.2.1 hC.2
  exact anchoredOn_comp_src hnd hT hTy hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' hng hT.2 hTy.2.1 hC.2) hocc hsrc

/-- A tensor of anchored recipes is anchored. -/
theorem anchoredRecipe_tensor {f g : SymPlGH.Record.Direct.Expr} (hf : AnchoredRecipe ws listOne tsrc rail tl f)
    (hg : AnchoredRecipe ws listOne tsrc rail tl g) : AnchoredRecipe ws listOne tsrc rail tl (.tensor f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_tensor hr
  exact anchoredOn_tensor hnd hT hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' (List.nodup_append.mp hnd).2.1 hT.2 hTy.2 hC.2)

/-- A tensor of fed recipes is fed. -/
theorem fedRecipe_tensor {f g : SymPlGH.Record.Direct.Expr} (hf : FedRecipe ws listOne tsrc rail tl f)
    (hg : FedRecipe ws listOne tsrc rail tl g) : FedRecipe ws listOne tsrc rail tl (.tensor f g) := by
  intro ws' r' hr hnd hT hTy hC
  obtain ⟨f', g', rfl, hf', hg'⟩ := wordsRel_tensor hr
  exact fed_tensor hnd hT hC (hf ws' f' hf' (List.nodup_append.mp hnd).1 hT.1 hTy.1 hC.1)
    (hg ws' g' hg' (List.nodup_append.mp hnd).2.1 hT.2 hTy.2 hC.2)

/-! ## The atoms of spellings -/

/-- A coupon not of list one is fed. -/
theorem fedRecipe_coupon_occ {l s t : ℕ} (hl : listOne l = false) :
    FedRecipe ws listOne tsrc rail tl (.coupon l s t) := by
  intro ws' r' hr hnd _ _ _
  obtain ⟨s', t', rfl, -, -⟩ := wordsRel_coupon hr
  exact fed_coupon_occ hnd hl

/-- An identity is fed. -/
theorem fedRecipe_identity (w : ℕ) : FedRecipe ws listOne tsrc rail tl (.identity w) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨w', rfl, -⟩ := wordsRel_identity hr
  exact fed_identity w'

/-- A cap is fed. -/
theorem fedRecipe_cap (w : ℕ) : FedRecipe ws listOne tsrc rail tl (.cap w) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨w', rfl, -⟩ := wordsRel_cap hr
  exact fed_cap w'

/-- A cup is anchored. -/
theorem anchoredRecipe_cup (w : ℕ) : AnchoredRecipe ws listOne tsrc rail tl (.cup w) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨w', rfl, -⟩ := wordsRel_cup hr
  exact anchoredOn_cup w'

/-- A list-one coupon with a rail target word is fed. -/
theorem fedRecipe_coupon_rail {l s t : ℕ} (hl : listOne l = true)
    (hrail : ∀ a ∈ ws.word t, rail a = true) : FedRecipe ws listOne tsrc rail tl (.coupon l s t) := by
  intro ws' r' hr _ _ _ _
  obtain ⟨s', t', rfl, -, ht⟩ := wordsRel_coupon hr
  refine fed_coupon_rail hl fun j hj => hrail _ ?_
  rw [← ht]
  unfold letterOf
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

end Expr

end SymPlGH.Record.Direct
