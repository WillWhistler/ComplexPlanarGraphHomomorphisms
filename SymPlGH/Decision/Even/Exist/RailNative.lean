module

public import SymPlGH.Decision.Even.Exist.SiteObjects
public import SymPlGH.Even.Support.TableBridge
public import SymPlGH.Even.Direct.Even.EvenIslandInputs
public import SymPlGH.Even.Direct.FieldDecoderRange
public import SymPlGH.Even.Direct.RecordAnchored
public import SymPlGH.Even.Direct.Even.EvenFieldDecoderPlaced
public import SymPlGH.Even.Direct.RailCoordsOf
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Decision.Even.Exist.BankFill

/-!
# A coupon actual at a type ending at a strand is a native state of an old word and a site

Section 14 (the coordinates of the table with the strands: a strand letter
reads the colour of its port) and Theorem 42.2 (actualness of the pieces).

A coupon of the replay table actual at the type `[] → Z [A_s]` for a word `Z` of old letters (`ActualAt`: a nonzero
multiple of the compression, by the coordinates of the letters and of the strand, of an actual placed gadget) is a
native state of the tensor product of the old word `Z` and the physical site of the shore `s`
(`RailState.railState_mem`). The physical word, the currents and the chart of the rail word `Z [A_s]` are those of
the tensor product: the strand letter has the one port of its shore, current `0`, and its coordinate is the pin of
the colour of the shore (`rail_chart_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.NativeOwner
open scoped Matrix Kronecker BigOperators

/-- Reading a list that is `l₂` with `b` appended is appending `b` to the reading of `l₂`. -/
theorem get_comp_cast_append {α : Type} {l₁ l₂ : List α} {b : α} (h : l₁ = l₂ ++ [b])
    (e : l₂.length + 1 = l₁.length) : l₁.get ∘ Fin.cast e = Fin.append l₂.get (fun _ : Fin 1 => b) := by
  subst h
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left, List.getElem_append_left]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [Fin.append_right, List.getElem_append_right]

/-- The current of a list ending in zero is the current of the rest with zero appended. -/
theorem currentAt_comp_cast_append {q' : ℕ} {P : Presentation q' q'} (R : ResiduePalette P)
    {c₁ c₂ : List R.PortCurrent} {n m : ℕ} (h : c₁ = c₂ ++ [0]) (hn : c₂.length = n) (e : n + 1 = m) :
    (currentAt R c₁ : Fin m → R.PortCurrent) ∘ Fin.cast e =
      Fin.append (currentAt R c₂ : Fin n → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) := by
  subst h hn e
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left, currentAt]
    rw [Fin.val_cast, Fin.val_castAdd, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left j.isLt]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [currentAt, Fin.append_right]

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace RailState

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- No old letter is one of the two strand letters of the replay table. -/
theorem old_ne_strand {x : ℕ} (hx : x ∈ E.oldLetters) :
    x ≠ (I.replayTable FD typing).L.strandL ∧ x ≠ (I.replayTable FD typing).L.strandR := by
  have h := (I.replayTable FD typing).physicalLetters
  exact ⟨fun e => h.1 (e ▸ hx), fun e => h.2.1 (e ▸ hx)⟩

include I FD typing in
/-- The current word of a word of old letters has the length of its fine word. -/
theorem wordCurrent_length {Z : Word} (hZ : ∀ a ∈ Z, a.1 ∈ E.oldLetters) :
    (wordCurrent D.residuePalette E.current Z).length = (wordFine E.fine Z).length := by
  have hne : ∀ a ∈ Z, a.1 ≠ (I.replayTable FD typing).L.strandL ∧ a.1 ≠ (I.replayTable FD typing).L.strandR :=
    fun a ha => old_ne_strand I FD typing (hZ a ha)
  rw [← wordCurrent_tableRail _ hne, ← wordFine_tableRail _ hne]
  exact SymPlGH.Record.Direct.wordCurrent_length
    (SymPlGH.Record.Direct.EvenTableInputs.replayTable_railCoords I FD typing).currentLength Z
    fun a ha => List.mem_append_left _ (hZ a ha)

/-- **The chart of a rail word** `Z [A_s]`: the coordinates of the old word and the pin of the colour of the shore. -/
theorem rail_chart_eq (s : Bool)
    (control : CheckerboardEncoderControl D.residuePalette s
      (if s then (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
        else (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q))
      D.presentation.field.complexEmbedding)
    {Z : Word} (hZ : ∀ a ∈ Z, a.1 ∈ E.oldLetters)
    (y : Fin ((OldTable.flatObj E Z).n + 1) → Fin q ⊕ Fin q)
    (t : WordAssign E.dim Z) (x : Fin q) :
    ((OldTable.flatObj E Z).tensor (siteObj control)).chart y (t, x) =
      E.K.complexEmbedding (wordEmbed (tableRailFine (I.replayTable FD typing).L E.fine)
        (tableRailEmbed (I.replayTable FD typing).L E.embed) (Z ++ [((I.replayTable FD typing).L.strand s, false)])
        (WordAssign.toList Z t ++ [x.val]) (List.ofFn y)) := by
  have hne : ∀ a ∈ Z, a.1 ≠ (I.replayTable FD typing).L.strandL ∧ a.1 ≠ (I.replayTable FD typing).L.strandR :=
    fun a ha => old_ne_strand I FD typing (hZ a ha)
  have hLR := SymPlGH.Record.Direct.EvenTableInputs.replayTable_strandsApart I FD typing
  have hof : List.ofFn y = List.ofFn (fun j => y (Fin.castAdd 1 j)) ++ [y (Fin.natAdd _ 0)] := by
    rw [List.ofFn_add]
    rfl
  rw [hof, wordEmbed_append Z _ _ _ _ _ (WordAssign.length_toList Z t)
      (by rw [List.length_ofFn, wordFine_tableRail _ hne]; rfl),
    wordEmbed_tableRail _ hne, map_mul]
  have hstr : wordEmbed (tableRailFine (I.replayTable FD typing).L E.fine)
      (tableRailEmbed (I.replayTable FD typing).L E.embed) [((I.replayTable FD typing).L.strand s, false)] [x.val]
      [y (Fin.natAdd _ 0)] = if y (Fin.natAdd _ 0) = strandColour s x then 1 else 0 := by
    simp only [wordEmbed, orEmbed, orFine, Bool.false_eq_true, ↓reduceIte, tableRailFine_strand _ _ hLR s,
      List.length_singleton, List.take_one, List.drop_one, List.head?_cons, Option.toList_some, List.tail_cons,
      mul_one]
    rw [tableRailEmbed_strand_singleton hLR s x.val, dite_eq_left x.isLt]
  rw [hstr]
  show (OldTable.flatChart E Z ⊗ₖ physicalPinChart (singleHostNumbering _)) _ (t, x) = _
  rw [Matrix.kroneckerMap_apply, pin_apply]
  congr 1
  have hc : (if s then (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
      else (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)) x = strandColour s x := by
    cases s <;> rfl
  rw [hc]
  split_ifs <;> simp

/-- The replay table gives each old letter its dimension. -/
theorem alphabet_dim_old {x : ℕ} (hx : x ∈ E.oldLetters) : (I.replayTable FD typing).alphabet.dim x = E.dim x := by
  have h := (I.replayTable FD typing).physicalLetters
  show (if x = (I.replayTable FD typing).L.strandL ∨ x = (I.replayTable FD typing).L.strandR ∨
      x = (I.replayTable FD typing).L.host then q else E.dim x) = E.dim x
  refine ite_eq_right fun e => ?_
  rcases e with e | e | e
  · exact h.1 (e ▸ hx)
  · exact h.2.1 (e ▸ hx)
  · exact h.2.2 (e ▸ hx)

/-- The replay table gives each strand letter dimension `q`. -/
theorem alphabet_dim_strand (s : Bool) :
    (I.replayTable FD typing).alphabet.dim ((I.replayTable FD typing).L.strand s) = q := by
  show (if (I.replayTable FD typing).L.strand s = (I.replayTable FD typing).L.strandL ∨
      (I.replayTable FD typing).L.strand s = (I.replayTable FD typing).L.strandR ∨
      (I.replayTable FD typing).L.strand s = (I.replayTable FD typing).L.host then q else _) = q
  refine ite_eq_left ?_
  cases s
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- **A coupon actual at a type ending at a strand is a native state** of the old word and the site of the shore
Theorem 14.1 and Lemma 14.20: the read of the actual gadget in the chart of the tensor product. -/
theorem railState_mem (s : Bool)
    (control : CheckerboardEncoderControl D.residuePalette s
      (if s then (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
        else (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q))
      D.presentation.field.complexEmbedding)
    {l : ℕ} {Z : Word} (hZ : ∀ a ∈ Z, a.1 ∈ E.oldLetters)
    (hact : (I.replayTable FD typing).ActualAt D.residuePalette E.ι E.fine E.embed E.current l
      ([], Z ++ [((I.replayTable FD typing).L.strand s, false)])) :
    (Matrix.of fun (p : WordAssign E.dim Z × Fin q) (_ : Unit) => E.K.complexEmbedding
      ((I.replayTable FD typing).alphabet.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)])
        (WordAssign.toList Z p.1 ++ [p.2.val]) [])) ∈
      (unitObj D.residuePalette).Hom ((OldTable.flatObj E Z).tensor (siteObj control)) := by
  obtain ⟨G, c, hc, hG⟩ := hact
  have hne : ∀ a ∈ Z, a.1 ≠ (I.replayTable FD typing).L.strandL ∧ a.1 ≠ (I.replayTable FD typing).L.strandR :=
    fun a ha => old_ne_strand I FD typing (hZ a ha)
  have hLR := SymPlGH.Record.Direct.EvenTableInputs.replayTable_strandsApart I FD typing
  have hF1 : wordFine (tableRailFine (I.replayTable FD typing).L E.fine)
      (Z ++ [((I.replayTable FD typing).L.strand s, false)]) = wordFine E.fine Z ++ [s] := by
    rw [wordFine_append, wordFine_tableRail _ hne]
    simp [wordFine, orFine, tableRailFine_strand _ _ hLR s]
  have hC1 : wordCurrent D.residuePalette (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current)
      (Z ++ [((I.replayTable FD typing).L.strand s, false)]) = wordCurrent D.residuePalette E.current Z ++ [0] := by
    rw [wordCurrent_append, wordCurrent_tableRail _ hne]
    cases s <;> simp [wordCurrent, orCurrent, tableRailCurrent, PhysicalLabels.strand]
  have eb : (wordFine E.fine Z).length + 1 =
      (wordFine (tableRailFine (I.replayTable FD typing).L E.fine)
        (Z ++ [((I.replayTable FD typing).L.strand s, false)])).length := by
    rw [hF1, List.length_append]; rfl
  have hT := nativeSpan_cast (rfl : 0 = (wordFine (tableRailFine (I.replayTable FD typing).L E.fine) []).length) eb
    (table_mem_nativeSpan G)
  have hT' : (G.table.map D.presentation.field.complexEmbedding).submatrix
      (fun y : Fin ((OldTable.flatObj E Z).tensor (siteObj control)).n → Fin q ⊕ Fin q => y ∘ Fin.cast eb.symm)
      (fun x : Fin (unitObj D.residuePalette).n → Fin q ⊕ Fin q => x ∘ Fin.cast (rfl : 0 = 0)) ∈
      nativeSpan D.residuePalette (unitObj D.residuePalette).word ((OldTable.flatObj E Z).tensor (siteObj control)).word
        (unitObj D.residuePalette).cur ((OldTable.flatObj E Z).tensor (siteObj control)).cur := by
    have e1 : (unitObj D.residuePalette).word =
        (wordFine (tableRailFine (I.replayTable FD typing).L E.fine) []).get ∘ Fin.cast rfl := funext fun i => i.elim0
    have e2 : ((OldTable.flatObj E Z).tensor (siteObj control)).word =
        (wordFine (tableRailFine (I.replayTable FD typing).L E.fine)
          (Z ++ [((I.replayTable FD typing).L.strand s, false)])).get ∘ Fin.cast eb :=
      (get_comp_cast_append hF1 eb).symm
    have e3 : (unitObj D.residuePalette).cur =
        currentAt D.residuePalette (wordCurrent D.residuePalette
          (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current) []) ∘ Fin.cast rfl :=
      funext fun i => i.elim0
    have e4 : ((OldTable.flatObj E Z).tensor (siteObj control)).cur =
        currentAt D.residuePalette (wordCurrent D.residuePalette
          (tableRailCurrent D.residuePalette (I.replayTable FD typing).L E.current)
          (Z ++ [((I.replayTable FD typing).L.strand s, false)])) ∘ Fin.cast eb :=
      (currentAt_comp_cast_append D.residuePalette hC1 (wordCurrent_length I FD typing hZ) eb).symm
    rw [e1, e2, e3, e4]
    exact hT
  have hK := compress_mem (Y := unitObj D.residuePalette) (Z := (OldTable.flatObj E Z).tensor (siteObj control)) hT'
  have key : (Matrix.of fun (p : WordAssign E.dim Z × Fin q) (_ : Unit) => E.K.complexEmbedding
      ((I.replayTable FD typing).alphabet.coupon l [] (Z ++ [((I.replayTable FD typing).L.strand s, false)])
        (WordAssign.toList Z p.1 ++ [p.2.val]) [])) =
      E.K.complexEmbedding c • (((OldTable.flatObj E Z).tensor (siteObj control)).chartᴴ *
        (G.table.map D.presentation.field.complexEmbedding).submatrix
          (fun y : Fin ((OldTable.flatObj E Z).tensor (siteObj control)).n → Fin q ⊕ Fin q => y ∘ Fin.cast eb.symm)
          (fun x : Fin (unitObj D.residuePalette).n → Fin q ⊕ Fin q => x ∘ Fin.cast (rfl : 0 = 0)) * (unitObj D.residuePalette).chart) := by
    ext ⟨t, x⟩ u
    have vo : Valid (I.replayTable FD typing).alphabet.dim (Z ++ [((I.replayTable FD typing).L.strand s, false)])
        (WordAssign.toList Z t ++ [x.val]) :=
      List.rel_append (valid_dim_congr (fun a ha => (alphabet_dim_old I FD typing (hZ a ha)).symm)
        (WordAssign.valid_toList Z t))
        (List.Forall₂.cons (by rw [alphabet_dim_strand I FD typing s]; exact x.isLt) List.Forall₂.nil)
    have : IsEmpty (Fin (wordFine (tableRailFine (I.replayTable FD typing).L E.fine) []).length) :=
      ⟨fun i => i.elim0⟩
    rw [Matrix.of_apply, hG _ [] vo List.Forall₂.nil, map_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply]
    have hu1 : (unitObj D.residuePalette).chart default u = 1 := rfl
    rw [hu1, mul_one]
    simp only [compress, map_sum, map_mul, E.star_emb, E.ι_emb]
    refine (Fintype.sum_equiv (Equiv.arrowCongr (finCongr eb) (Equiv.refl _)) _ _ fun y => ?_).symm
    rw [Fintype.sum_unique]
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.map_apply]
    have harr : ((finCongr eb).arrowCongr (Equiv.refl (Fin q ⊕ Fin q))) y = y ∘ Fin.cast eb.symm := rfl
    have hch := rail_chart_eq I FD typing s control hZ y t x
    have hw0 : wordEmbed (tableRailFine (I.replayTable FD typing).L E.fine)
        (tableRailEmbed (I.replayTable FD typing).L E.embed) [] []
        (List.ofFn (default : Fin (wordFine (tableRailFine (I.replayTable FD typing).L E.fine) []).length →
          Fin q ⊕ Fin q)) = 1 := rfl
    rw [harr, hw0, map_one, mul_one, ofFn_comp_cast,
      show orderedProductChart (OldTable.flatObj E Z).chart (siteObj control).chart y (t, x) = _ from hch]
    congr 2
  rw [key]
  exact Submodule.smul_mem _ _ hK

end RailState

end SymPlGH.Decision.Even.Exist
