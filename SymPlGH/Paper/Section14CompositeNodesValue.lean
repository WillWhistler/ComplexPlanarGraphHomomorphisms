module

public import SymPlGH.Paper.Section14CompositeNodesValid
public import SymPlGH.Paper.Section14RecordPlusValue
public import SymPlGH.Paper.Section14CompositeInsertBlocksValue
public import SymPlGH.Paper.Section14CompositeCupBlocksWord
public import SymPlGH.Paper.Section14CompositeRotationNodeValue

/-!
# The value of the discs of the nodes (Section 14.10, Lemma 14.43)

Every part of the expansion denotes one value on its strings, up to the entries at indices of no
assignment (`CDen.eqOn_of`); `pieceVal` chooses it. The disc of a node, written out, denotes the value of
the node of the expressions, read on the expanded strings (`nodes_den`), so that the expansion written along
the discs of the family has the value of `D⁺`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record (WordIdx)
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {pw : WordProgram} {dimE : ℕ → ℕ}

/-! ## The values of the parts of the nodes -/

theorem Body.term_append_equiv {W A : Type} (K : Kinds W A) : ∀ a b : Body W A,
    Term.Equiv K (Body.term K (a.append b)) (.tensor (Body.term K a) (Body.term K b))
  | .nil, b => .symm (.unit_tensor _)
  | .disc d r, b => .trans (.tensor_right _ (Body.term_append_equiv K r b)) (.symm (.tensor_assoc _ _ _))
  | .leg w r, b => .trans (.tensor_right _ (Body.term_append_equiv K r b)) (.symm (.tensor_assoc _ _ _))

variable (Cat : PlusCatalogue P) (ws : WordProgram) (dimE : ℕ → ℕ) (wk : ℕ → Word)

/-- **A composite of parts that denote their values**, on listed letters. -/
def PartsDen (t : Term Letter (Piece P)) : Prop :=
  (∀ a ∈ t.parts, CDen (Cat.plusProgram ws) a.expr (pieceVal (Cat.plusProgram ws) a) ∧ Cat.Listed a.src ∧
      Cat.Listed a.tgt) ∧ ∀ w ∈ t.idents, Cat.Listed w

theorem partsDen_comp {f g : Term Letter (Piece P)} (hf : PartsDen Cat ws f) (hg : PartsDen Cat ws g) :
    PartsDen Cat ws (.comp f g) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a),
    fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem partsDen_tensor {f g : Term Letter (Piece P)} (hf : PartsDen Cat ws f) (hg : PartsDen Cat ws g) :
    PartsDen Cat ws (.tensor f g) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hf.1 a) (hg.1 a),
    fun w hw => (List.mem_append.mp hw).elim (hf.2 w) (hg.2 w)⟩

theorem partsDen_ident {w : Word} (h : Cat.Listed w) : PartsDen Cat ws (.ident w) :=
  ⟨fun a ha => by simp [Term.parts] at ha, fun w' hw => by simp [Term.idents] at hw; rw [hw]; exact h⟩

theorem partsDen_atom {a : Piece P} (h : CDen (Cat.plusProgram ws) a.expr (pieceVal (Cat.plusProgram ws) a))
    (hs : Cat.Listed a.src) (ht : Cat.Listed a.tgt) : PartsDen Cat ws (.atom a) :=
  ⟨fun a' ha => by simp [Term.parts] at ha; subst ha; exact ⟨h, hs, ht⟩, fun w hw => by simp [Term.idents] at hw⟩

/-- **The value of a composite of the parts of a node**: it denotes its value, which reads the value `V` of the node
with the scalar `s`. -/
def ValOK (t : Term Letter (Piece P)) (V : NVal) (s : ℂ) : Prop :=
  PartsDen Cat ws t ∧ t.Typed (plusKinds Cat ws) ∧
    V.ReadsN dimE wk s (t.val dimE (pieceVal (Cat.plusProgram ws)))

/-- The values of the parts of a node. -/
def NodeValOK (np : NodeParts P) (V : NVal) (s : ℂ) : Prop :=
  (∀ Δ, np.disc = some Δ → ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) Δ) V s) ∧
  (∀ b, np.body = some b → ValOK Cat ws dimE wk (Body.term (plusKinds Cat ws) b) V s) ∧
  (∀ t, np.port = some t → ValOK Cat ws dimE wk t V s)

variable {Cat ws dimE wk}

/-- A composite with an equal composite: the value is read alike. -/
theorem ValOK.of_equiv {t t' : Term Letter (Piece P)} {V : NVal} {s : ℂ} (h : ValOK Cat ws dimE wk t V s)
    (e : Term.Equiv (plusKinds Cat ws) t t') (hp : PartsDen Cat ws t') : ValOK Cat ws dimE wk t' V s := by
  obtain ⟨-, ht, hr⟩ := h
  have so := Term.Equiv.sound (d := dimE) (kindsVal_pieceVal (pw := Cat.plusProgram ws) Cat ws) e
  exact ⟨hp, so.2.2.1.mp ht, hr.of_eqOn_datum (so.2.2.2 ht)⟩

theorem PartsDen.src_listed {t : Term Letter (Piece P)} (h : PartsDen Cat ws t) : Cat.Listed (t.src (plusKinds Cat ws)) := by
  induction t with
  | atom a => exact (h.1 a (by simp [Term.parts])).2.1
  | ident w => exact h.2 w (by simp [Term.idents])
  | comp f g ihf _ => exact ihf ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩
  | tensor f g ihf ihg =>
      simp only [Term.src, PlusCatalogue.listed_append]
      exact ⟨ihf ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩,
        ihg ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩⟩

theorem PartsDen.tgt_listed' {t : Term Letter (Piece P)} (h : PartsDen Cat ws t) : Cat.Listed (t.tgt (plusKinds Cat ws)) :=
  tgt_listed t (fun a ha => (h.1 a ha).2) h.2

theorem partsDen_comp_iff {f g : Term Letter (Piece P)} : PartsDen Cat ws (.comp f g) ↔ PartsDen Cat ws f ∧ PartsDen Cat ws g :=
  ⟨fun h => ⟨⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩,
    ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩⟩,
    fun h => partsDen_comp Cat ws h.1 h.2⟩

theorem partsDen_tensor_iff {f g : Term Letter (Piece P)} :
    PartsDen Cat ws (.tensor f g) ↔ PartsDen Cat ws f ∧ PartsDen Cat ws g :=
  ⟨fun h => ⟨⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩,
    ⟨fun a ha => h.1 a (by simp [Term.parts, ha]), fun w hw => h.2 w (by simp [Term.idents, hw])⟩⟩,
    fun h => partsDen_tensor Cat ws h.1 h.2⟩

theorem partsDen_ident_iff {w : Word} : PartsDen Cat ws (.ident w) ↔ Cat.Listed w :=
  ⟨fun h => h.2 w (by simp [Term.idents]), partsDen_ident Cat ws⟩

/-- **Equal composites have their parts on listed letters together.** -/
theorem Term.Equiv.partsDen {t t' : Term Letter (Piece P)} (e : Term.Equiv (plusKinds Cat ws) t t') :
    PartsDen Cat ws t ↔ PartsDen Cat ws t' := by
  induction e with
  | refl _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp _ _ ihf ihg => rw [partsDen_comp_iff, partsDen_comp_iff, ihf, ihg]
  | tensor _ _ ihf ihg => rw [partsDen_tensor_iff, partsDen_tensor_iff, ihf, ihg]
  | comp_assoc f g h => simp only [partsDen_comp_iff]; tauto
  | tensor_assoc f g h => simp only [partsDen_tensor_iff]; tauto
  | id_comp f =>
      rw [partsDen_comp_iff, partsDen_ident_iff]
      exact ⟨fun h => h.2, fun h => ⟨h.src_listed, h⟩⟩
  | comp_id f =>
      rw [partsDen_comp_iff, partsDen_ident_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h.tgt_listed'⟩⟩
  | unit_tensor f => rw [partsDen_tensor_iff, partsDen_ident_iff]; exact ⟨fun h => h.2, fun h => ⟨by simp, h⟩⟩
  | tensor_unit f => rw [partsDen_tensor_iff, partsDen_ident_iff]; exact ⟨fun h => h.1, fun h => ⟨h, by simp⟩⟩
  | ident_append u v => simp only [partsDen_tensor_iff, partsDen_ident_iff, PlusCatalogue.listed_append]
  | interchange f g _ k _ _ => simp only [partsDen_comp_iff, partsDen_tensor_iff]; tauto

/-- A composite with an equal composite: the value is read alike. -/
theorem ValOK.of_equiv' {t t' : Term Letter (Piece P)} {V : NVal} {s : ℂ} (h : ValOK Cat ws dimE wk t V s)
    (e : Term.Equiv (plusKinds Cat ws) t t') : ValOK Cat ws dimE wk t' V s :=
  h.of_equiv e ((Term.Equiv.partsDen e).mp h.1)

theorem valOK_atom (h : PieceHyps Cat ws dimE) {a : Piece P} {N V : NVal} {s : ℂ}
    (hc : CDen (Cat.plusProgram ws) a.expr N) (hs : N.src = a.src) (ht : N.tgt = a.tgt)
    (ls : Cat.Listed a.src) (lt : Cat.Listed a.tgt) (hr : V.ReadsN dimE wk s N) :
    ValOK Cat ws dimE wk (.atom a) V s := by
  refine ⟨partsDen_atom Cat ws (pieceVal_cden hc hs ht) ls lt, trivial, hr.of_eqOn_datum ?_⟩
  exact (pieceVal_eqOn hc hs ht (h.dfits (hs ▸ ls)) (h.dfits (ht ▸ lt))).symm

theorem valOK_unit_right {t : Term Letter (Piece P)} {V : NVal} {s : ℂ} (h : ValOK Cat ws dimE wk t V s) :
    ValOK Cat ws dimE wk (.tensor t (.ident [])) V s :=
  h.of_equiv (.symm (.tensor_unit t)) (partsDen_tensor Cat ws h.1 (partsDen_ident Cat ws (by simp)))

theorem valOK_local (h : PieceHyps Cat ws dimE) {a : Piece P} {V : NVal} {s : ℂ} (ha : ValOK Cat ws dimE wk (.atom a) V s)
    (lt : Cat.Listed a.tgt) :
    ValOK Cat ws dimE wk (.comp (.atom a) (.tensor (.ident a.tgt) (.ident []))) V s := by
  refine ha.of_equiv (.symm (.trans (.comp_right _ (.tensor_unit _)) (.comp_id' _ rfl))) ?_
  exact partsDen_comp Cat ws ha.1 (partsDen_tensor Cat ws (partsDen_ident Cat ws lt) (partsDen_ident Cat ws (by simp)))

theorem valOK_tensor {f g : Term Letter (Piece P)} {Vf Vg : NVal} {sf sg : ℂ}
    (hf : ValOK Cat ws dimE wk f Vf sf) (hg : ValOK Cat ws dimE wk g Vg sg) :
    ValOK Cat ws dimE wk (.tensor f g) (Vf.tensor Vg) (sf * sg) :=
  ⟨partsDen_tensor Cat ws hf.1 hg.1, ⟨hf.2.1, hg.2.1⟩, readsN_tensor hf.2.2 hg.2.2⟩

theorem valOK_comp {f g : Term Letter (Piece P)} {Vf Vg : NVal} {sf sg : ℂ}
    (hf : ValOK Cat ws dimE wk f Vf sf) (hg : ValOK Cat ws dimE wk g Vg sg) (hV : Vf.tgt = Vg.src)
    (ht : f.tgt (plusKinds Cat ws) = g.src (plusKinds Cat ws)) :
    ValOK Cat ws dimE wk (.comp f g) (NVal.comp (wholeDim dimE wk) Vf Vg) (sf * sg) :=
  ⟨partsDen_comp Cat ws hf.1 hg.1, ⟨hf.2.1, hg.2.1, ht⟩, readsN_comp hV hf.2.2 hg.2.2⟩

theorem ValOK.scale_eq {t : Term Letter (Piece P)} {V : NVal} {s s' : ℂ} (h : ValOK Cat ws dimE wk t V s)
    (e : s = s') : ValOK Cat ws dimE wk t V s' := e ▸ h

theorem ValOK.val_eq {t : Term Letter (Piece P)} {V V' : NVal} {s : ℂ} (h : ValOK Cat ws dimE wk t V s)
    (e : V = V') : ValOK Cat ws dimE wk t V' s := e ▸ h

theorem ValOK.of_eqOn_kit {t : Term Letter (Piece P)} {V V' : NVal} {s : ℂ} (h : ValOK Cat ws dimE wk t V' s)
    (e : NVal.EqOn (wholeDim dimE wk) V V') : ValOK Cat ws dimE wk t V s :=
  ⟨h.1, h.2.1, h.2.2.of_eqOn e⟩

theorem valOK_ident {U : Word} (hl : Cat.Listed (expandW wk U)) :
    ValOK Cat ws dimE wk (.ident (expandW wk U)) (NVal.idOn U) 1 :=
  ⟨partsDen_ident Cat ws hl, trivial, readsN_idOn U⟩

theorem valOK_cupAtom (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) (W : Word) :
    ValOK Cat ws dimE wk (.atom ((plusKinds Cat ws).cup (expandW wk W))) (NVal.cupOf W) 1 := by
  have hX : Cat.Listed (expandW wk W) := h.listedE hwl W
  have hc := cden_cupPorts h (leafPorts Cat ws (expandW wk W))
  rw [pws_leafPorts _ hX] at hc
  refine valOK_atom h hc rfl rfl (by simp [plusKinds]) ?_ (readsN_cupOf W)
  simp only [plusKinds, PlusCatalogue.listed_append]
  refine ⟨hX, fun a ha => ?_⟩
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact Cat.letters_dual b (hX b hb)

/-- **A cup placed in the front of a composite**: the composite followed by the cup reads the value with the cup
inserted. -/
theorem valOK_insert (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {t : Term Letter (Piece P)} {Va : NVal} {sa : ℂ} (ht : ValOK Cat ws dimE wk t Va sa) (U₁ U₂ W : Word)
    (hVa : Va.tgt = U₁ ++ U₂) (htgt : t.tgt (plusKinds Cat ws) = expandW wk U₁ ++ expandW wk U₂) :
    ValOK Cat ws dimE wk (.comp t (frontCup (plusKinds Cat ws) (expandW wk U₁).length (t.tgt (plusKinds Cat ws))
      (expandW wk W))) (NVal.insertOut U₁.length (NVal.cupOf W) Va) sa := by
  have lay : ValOK Cat ws dimE wk (frontCup (plusKinds Cat ws) (expandW wk U₁).length (t.tgt (plusKinds Cat ws))
      (expandW wk W)) ((NVal.idOn U₁).tensor ((NVal.cupOf W).tensor (NVal.idOn U₂))) 1 := by
    unfold frontCup
    rw [htgt, List.take_left' rfl, List.drop_left' rfl]
    exact (valOK_tensor (valOK_ident (h.listedE hwl U₁)) (valOK_tensor (valOK_cupAtom h hwl W)
      (valOK_ident (h.listedE hwl U₂)))).scale_eq (by ring)
  have hc := valOK_comp ht lay (by rw [hVa]; simp [NVal.tensor, NVal.idOn, NVal.cupOf])
    (by rw [src_frontCup])
  refine (hc.scale_eq (by ring)).of_eqOn_kit ?_
  exact insertOut_eqOn (wholeDim dimE wk) _ _ U₁ U₂ rfl hVa

/-- **The cup of a block placed in the front of a disc**: the disc with the cup reads the value with the cup
inserted. -/
theorem valOK_insertCup_disc (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {da : Disc Letter (Piece P)} {Va : NVal} {sa : ℂ} (hda : ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) da) Va sa)
    (v1 : da.Valid (plusKinds Cat ws)) (U₁ U₂ W : Word) (hVa : Va.tgt = U₁ ++ U₂)
    (htgt : Disc.front (plusKinds Cat ws) da = expandW wk U₁ ++ expandW wk U₂)
    (hpos : da.Placeable (plusKinds Cat ws) (expandW wk U₁).length) :
    ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) (da.insertCup (plusKinds Cat ws) (expandW wk U₁).length
      (expandW wk W))) (NVal.insertOut U₁.length (NVal.cupOf W) Va) sa := by
  have hT := (Disc.term_typed _ da v1).2.2
  have := valOK_insert h hwl hda U₁ U₂ W hVa (by rw [hT, htgt])
  rw [hT] at this
  exact this.of_equiv' (.symm (Disc.term_insertCup da _ _ v1 hpos))

theorem expandW_flatten_map (L : List Word) : expandW wk L.flatten = (L.map (expandW wk)).flatten := by
  induction L with
  | nil => rfl
  | cons X L ih => rw [List.flatten_cons, expandW_append, ih]; rfl

/-- **The cups of the blocks of a string placed in the front of a disc**, nested: the disc with the cups reads the
value with the cup of the string inserted. -/
theorem valOK_insertCups (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a) :
    ∀ (NB : List Word), NB ≠ [] → ∀ (da : Disc Letter (Piece P)) (U₁ U₂ : Word) (Va : NVal) (sa : ℂ),
      ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) da) Va sa → da.Valid (plusKinds Cat ws) →
      Va.tgt = U₁ ++ U₂ → Disc.front (plusKinds Cat ws) da = expandW wk U₁ ++ expandW wk U₂ →
      da.Placeable (plusKinds Cat ws) (expandW wk U₁).length →
      (∀ X ∈ NB.map (expandW wk), ∀ w ∈ X, ¬ (plusKinds Cat ws).colour w) →
      ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws)
        (da.insertCups (plusKinds Cat ws) (expandW wk U₁).length (NB.map (expandW wk))))
        (NVal.insertOut U₁.length (NVal.cupOf NB.flatten) Va) sa
  | [], hne, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | [W], _, da, U₁, U₂, Va, sa, hda, v1, hVa, htgt, hpos, _ => by
      simpa [Disc.insertCups] using valOK_insertCup_disc h hwl hda v1 U₁ U₂ W hVa htgt hpos
  | W :: W' :: rest, _, da, U₁, U₂, Va, sa, hda, v1, hVa, htgt, hpos, hX => by
      have hle : (expandW wk U₁).length ≤ (Disc.front (plusKinds Cat ws) da).length := by
        rw [htgt, List.length_append]; omega
      have hXW : ∀ w ∈ expandW wk W, ¬ (plusKinds Cat ws).colour w := hX _ (by simp)
      have h1 := valOK_insertCup_disc h hwl hda v1 U₁ U₂ W hVa htgt hpos
      have v1' := Disc.valid_insertCup da _ _ hXW v1 hpos
      obtain ⟨hp', -⟩ := Disc.placeable_mid da _ (expandW wk W) v1 hle hpos
      have hVa1 : (NVal.insertOut U₁.length (NVal.cupOf W) Va).tgt = (U₁ ++ W) ++ (WordNode.dualWord W ++ U₂) := by
        simp [NVal.insertOut, NVal.cupOf, hVa]
      have hf1 : Disc.front (plusKinds Cat ws) (da.insertCup (plusKinds Cat ws) (expandW wk U₁).length (expandW wk W)) =
          expandW wk (U₁ ++ W) ++ expandW wk (WordNode.dualWord W ++ U₂) := by
        rw [Disc.front_insertCup da _ _ hpos, htgt, List.take_left' rfl, List.drop_left' rfl, dualStr_eq,
          expandW_append, expandW_append, expandW_dual]
        simp
      have hl1 : (expandW wk (U₁ ++ W)).length = (expandW wk U₁).length + (expandW wk W).length := by
        rw [expandW_append, List.length_append]
      have ih := valOK_insertCups h hwl (W' :: rest) (by simp) _ (U₁ ++ W) (WordNode.dualWord W ++ U₂) _ sa h1 v1'
        hVa1 hf1 (by rw [hl1]; exact hp') (fun X hX' => hX X (List.mem_cons_of_mem _ hX'))
      rw [hl1] at ih
      have e : NVal.EqOn (wholeDim dimE wk) (NVal.insertOut U₁.length (NVal.cupOf (W :: W' :: rest).flatten) Va)
          (NVal.insertOut (U₁ ++ W).length (NVal.cupOf (W' :: rest).flatten)
            (NVal.insertOut U₁.length (NVal.cupOf W) Va)) := by
        rw [List.length_append, List.flatten_cons]
        exact (insertOut_cup_nest_eqOn _ U₁ W _ U₂ Va hVa).symm
      exact ih.of_eqOn_kit e

/-- **A pairing in the front of a composite**: the composite followed by the pairing reads the closed value. -/
theorem valOK_close (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {t : Term Letter (Piece P)} {Va : NVal} {sa : ℂ} (ht : ValOK Cat ws dimE wk t Va sa) (U₁ W U₂ : Word)
    {p : ℕ} (hp : p < ws.length) (hW : ws.word p = W)
    (hVa : Va.tgt = U₁ ++ (W ++ (WordNode.dualWord W ++ U₂)))
    (htgt : t.tgt (plusKinds Cat ws) = expandW wk U₁ ++ (expandW wk W ++ WordNode.dualWord (expandW wk W)) ++
      expandW wk U₂) :
    ValOK Cat ws dimE wk (.comp t (.tensor (.ident (expandW wk U₁)) (.tensor (.atom ⟨.pairing,
      .cap (Cat.flatAddr ws p, true), expandW wk W ++ WordNode.dualWord (expandW wk W), []⟩) (.ident (expandW wk U₂)))))
      (NVal.closeOut (wholeDim dimE wk) U₁.length W.length Va) sa := by
  have hc := cden_capNodeDual (P := P) (Cat := Cat) (dimE := dimE) (wk := wk) h hwl hp
  rw [hW] at hc
  have hpl : Cat.Listed (expandW wk W ++ WordNode.dualWord (expandW wk W)) := by
    rw [← expandW_dual]; rw [← expandW_app]; exact h.listedE hwl _
  have pa : ValOK Cat ws dimE wk (.atom ⟨.pairing, .cap (Cat.flatAddr ws p, true),
      expandW wk W ++ WordNode.dualWord (expandW wk W), []⟩) (NVal.capOf (WordNode.dualWord W)) 1 :=
    valOK_atom h hc (by simp [NVal.capOf, expandW_dual, dualWord_dualWord_disc]) rfl hpl (by simp)
      (readsN_capOf (WordNode.dualWord W))
  have lay := (valOK_tensor (valOK_ident (h.listedE hwl U₁)) (valOK_tensor pa (valOK_ident (h.listedE hwl U₂)))).scale_eq
    (show (1 : ℂ) * (1 * 1) = 1 by ring)
  have hc2 := valOK_comp ht lay (by rw [hVa]; simp [NVal.tensor, NVal.idOn, NVal.capOf, dualWord_dualWord_disc])
    (by rw [htgt]; simp [Term.src, plusKinds])
  refine (hc2.scale_eq (by ring)).of_eqOn_kit ?_
  exact closeOut_eqOn (wholeDim dimE wk) Va U₁ W U₂ hVa

/-- **The cup of `A` around the cup of `B` around a vector** is the cup of `A B` around the vector. -/
theorem insertOut_cupOf_nest_eqOn {d : ℕ → ℕ} (A B : Word) (V : NVal) (hV : V.src = []) :
    NVal.EqOn d (NVal.insertOut A.length (NVal.insertOut B.length V (NVal.cupOf B)) (NVal.cupOf A))
      (NVal.insertOut (A ++ B).length V (NVal.cupOf (A ++ B))) := by
  obtain ⟨vs, T, vf⟩ := V
  dsimp only at hV
  subst hV
  have hA : (WordNode.dualWord A).length = A.length := len_dualWord A
  have hB : (WordNode.dualWord B).length = B.length := len_dualWord B
  have et : (NVal.insertOut A.length (NVal.insertOut B.length ⟨[], T, vf⟩ (NVal.cupOf B)) (NVal.cupOf A)).tgt =
      A ++ (B ++ (T ++ (WordNode.dualWord B ++ WordNode.dualWord A))) := by
    simp [NVal.insertOut, NVal.cupOf]
  refine ⟨rfl, ?_, fun o i ho hi => ?_⟩
  · rw [et]
    simp only [NVal.insertOut, NVal.cupOf, WordNode.dualWord_append, List.length_append]
    rw [show A ++ B ++ (WordNode.dualWord B ++ WordNode.dualWord A) = (A ++ B) ++ (WordNode.dualWord B ++ WordNode.dualWord A)
      from rfl, List.take_left' (by simp), List.drop_left' (by simp)]
    simp
  rw [et] at ho
  change Valid d [] i at hi
  obtain rfl := Section14Record.valid_nil_iff.mp hi
  obtain ⟨a, r1, rfl, ha, hr1⟩ := valid_split d ho
  obtain ⟨b, r2, rfl, hb, hr2⟩ := valid_split d hr1
  obtain ⟨t, r3, rfl, ht, hr3⟩ := valid_split d hr2
  obtain ⟨b', a', rfl, hb', ha'⟩ := valid_split d hr3
  have la := valid_length ha
  have lb := valid_length hb
  have lt := valid_length ht
  have lb' := valid_length hb'
  have la' := valid_length ha'
  rw [hB, ← lb] at lb'
  rw [hA, ← la] at la'
  simp only [NVal.insertOut, NVal.cupOf, List.length_append, hA, hB]
  simp only [← la, ← lb, ← lt]
  simp [List.take_append, List.drop_append, Nat.add_assoc, lb', la', hA, hB, ← la, ← lb, ← lt]
  simp only [List.drop_eq_nil_of_le (show a.length ≤ _ from Nat.le_add_right _ _),
    List.drop_eq_nil_of_le (show b.length ≤ _ from Nat.le_add_right _ _),
    List.drop_eq_nil_of_le (show t.length ≤ _ from Nat.le_add_right _ _),
    List.take_of_length_le (show a.length ≤ _ from Nat.le_add_right _ _),
    List.take_of_length_le (show b.length ≤ _ from Nat.le_add_right _ _),
    List.take_of_length_le (show t.length ≤ _ from Nat.le_add_right _ _),
    List.take_of_length_le (show t.length ≤ t.length from le_rfl), List.nil_append]
  have key : b' ++ a' = b.reverse ++ a.reverse ↔ b' = b.reverse ∧ a' = a.reverse :=
    ⟨fun e => List.append_inj e (by simp [lb']), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  by_cases h1 : a' = a.reverse <;> by_cases h2 : b' = b.reverse <;> simp [key, h1, h2]

/-- The empty cup around a vector is the vector. -/
theorem insertOut_cupOf_nil_eqOn {d : ℕ → ℕ} (V : NVal) (hV : V.src = []) :
    NVal.EqOn d (NVal.insertOut 0 V (NVal.cupOf [])) V := by
  obtain ⟨vs, T, vf⟩ := V
  dsimp only at hV
  subst hV
  refine ⟨rfl, by simp [NVal.insertOut, NVal.cupOf, WordNode.dualWord], fun o i ho hi => ?_⟩
  change Valid d [] i at hi
  obtain rfl := Section14Record.valid_nil_iff.mp hi
  have lo : o.length = T.length := valid_length (by simpa [NVal.insertOut, NVal.cupOf, WordNode.dualWord] using ho)
  simp [NVal.insertOut, NVal.cupOf, ← lo, List.drop_eq_nil_of_le (le_of_eq rfl)]

/-- **A wrap (C2) by `X` with the identity as `χ`**, around a disc whose composite reads a vector, reads the cup of
`X` around the vector. -/
theorem valOK_wrap (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    {Δ : Disc Letter (Piece P)} {V : NVal} {s : ℂ} (hd : ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) Δ) V s)
    (hVs : V.src = []) (X : Word) :
    ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) (.wrap [] (expandW wk X) (.ident (expandW wk X)) Δ))
      (NVal.insertOut X.length V (NVal.cupOf X)) s := by
  have hsrc : (Disc.term (plusKinds Cat ws) Δ).src (plusKinds Cat ws) = [] := by
    rw [← Term.val_src (d := dimE) (kindsVal_pieceVal (pw := Cat.plusProgram ws) Cat ws), hd.2.2.1, hVs]; rfl
  have i0 := valOK_ident (Cat := Cat) (ws := ws) (dimE := dimE) (U := []) (h.listedE hwl [])
  have iX := valOK_ident (Cat := Cat) (ws := ws) (dimE := dimE) (U := X) (h.listedE hwl X)
  have iD := valOK_ident (Cat := Cat) (ws := ws) (dimE := dimE) (U := WordNode.dualWord X) (h.listedE hwl _)
  have l1 := valOK_tensor i0 (valOK_cupAtom h hwl X)
  have l2 := valOK_tensor iX iD
  have l3 := valOK_tensor iX (valOK_tensor hd iD)
  have m := valOK_comp l2 l3 (by simp only [NVal.tensor, NVal.idOn, hVs, List.nil_append]) (by simp [Term.src, Term.tgt, hsrc])
  have e0 : expandW wk ([] : Word) = [] := rfl
  have full := valOK_comp l1 m (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp])
    (by simp [Term.src, Term.tgt, plusKinds, expandW_dual, e0])
  simp only [Disc.term]
  rw [dualStr_eq, ← expandW_dual]
  refine (full.scale_eq (by ring)).of_eqOn_kit ?_
  have hT : ((NVal.idOn X).tensor (V.tensor (NVal.idOn (WordNode.dualWord X)))).src = X ++ WordNode.dualWord X := by
    simp [NVal.tensor, NVal.idOn, hVs]
  refine (insertOut_eqOn (wholeDim dimE wk) V (NVal.cupOf X) X (WordNode.dualWord X) hVs rfl).trans ?_
  refine NVal.EqOn.comp (NVal.unit_tensor_eqOn _).symm ?_ (by simp [NVal.cupOf, hT])
  exact ((NVal.EqOn.comp (tensor_idOn_eqOn X (WordNode.dualWord X)) (NVal.EqOn.refl _) (by rw [hT]; rfl)).trans
    (comp_idOn_left' _ hT)).symm

/-- **The wraps (C2) by the duals of the factors of a list of items**, around a disc whose composite reads a vector,
read the cup of the dual of the string of the items around the vector. -/
theorem valOK_wrapItems (h : PieceHyps Cat ws dimE) (hwl : ∀ a, Cat.wl a = wholeWord wk a)
    (hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram ws) → discLetters Cat ws l = expandW wk (itemsWord ws l)) :
    ∀ (l : List Item) (Δ : Disc Letter (Piece P)) (V : NVal) (s : ℂ), (∀ it ∈ l, it.InProgram ws) →
      ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) Δ) V s → V.src = [] →
      ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) (wrapItems Cat ws Δ l))
        (NVal.insertOut (WordNode.dualWord (itemsWord ws l)).length V (NVal.cupOf (WordNode.dualWord (itemsWord ws l)))) s
  | [], Δ, V, s, _, hd, hV => by
      refine hd.of_eqOn_kit ?_
      simp only [itemsWord, WordNode.dualWord]
      exact insertOut_cupOf_nil_eqOn V hV
  | it :: rest, Δ, V, s, hin, hd, hV => by
      have h1 : ∀ it' ∈ [it], it'.InProgram ws := fun it' e => hin it' (by simp at e; simp [e])
      have h2 : ∀ it' ∈ rest, it'.InProgram ws := fun it' e => hin it' (List.mem_cons_of_mem _ e)
      rw [wrapItems, hLe [it] h1, ← expandW_dual]
      have w1 := valOK_wrap h hwl hd hV (WordNode.dualWord (itemsWord ws [it]))
      have w2 := valOK_wrapItems h hwl hLe rest _ _ s h2 w1 rfl
      refine w2.of_eqOn_kit ?_
      rw [show it :: rest = [it] ++ rest from rfl, itemsWord_append, WordNode.dualWord_append]
      exact (insertOut_cupOf_nest_eqOn _ _ V hV).symm

theorem comp_val {na nm : NodeParts P} {S T : List Item} {Va Vm : NVal} {sa sm : ℂ}
    (hok : PartsOK Cat ws (compParts Cat ws na nm) S T)
    (p1 : ∀ t, na.port = some t → ValOK Cat ws dimE wk t Va sa)
    (b2 : ∀ b, nm.body = some b → ValOK Cat ws dimE wk (Body.term (plusKinds Cat ws) b) Vm sm)
    (hV : Va.tgt = Vm.src) :
    NodeValOK Cat ws dimE wk (compParts Cat ws na nm) (NVal.comp (wholeDim dimE wk) Va Vm) (sa * sm) := by
  unfold compParts at hok ⊢
  split
  · next l b hl hb =>
    split_ifs with h0
    · simp only [hl, hb, if_pos h0] at hok
      obtain ⟨v, -, -, -⟩ := hok.1 _ rfl
      have ht : l.tgt (plusKinds Cat ws) = (Body.term (plusKinds Cat ws) b).src (plusKinds Cat ws) := by
        rw [(Body.term_typed _ b v.1).2.1]; exact v.2.2.2.2.1
      have hc := valOK_comp (p1 l hl) (b2 b hb) hV ht
      refine ⟨fun Δ e => ?_, fun bb e => ?_, fun t e => by cases e⟩
      · cases e; exact hc
      · cases e; exact valOK_unit_right hc
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩

/-- **The value of a disc followed by a regrouping of its front**: the composite of the disc with the juxtaposition
of identities of the second node is the disc itself, and it reads the composite of the two values. -/
theorem regroup_val {na nb : NodeParts P} {xa ya xb yb : List Item} {Va Vb : NVal} {sa sb : ℂ}
    (oka : PartsOK Cat ws na xa ya) (okb : PartsOK Cat ws nb xb yb)
    (hw : discLetters Cat ws ya = discLetters Cat ws xb)
    (hok : PartsOK Cat ws (compParts Cat ws na nb) xa yb)
    (d1 : ∀ Δ, na.disc = some Δ → ValOK Cat ws dimE wk (Disc.term (plusKinds Cat ws) Δ) Va sa)
    (p1 : ∀ t, na.port = some t → ValOK Cat ws dimE wk t Va sa)
    (p2 : ∀ t, nb.port = some t → ValOK Cat ws dimE wk t Vb sb)
    (b2 : ∀ b, nb.body = some b → ValOK Cat ws dimE wk (Body.term (plusKinds Cat ws) b) Vb sb)
    (hV : Va.tgt = Vb.src) :
    NodeValOK Cat ws dimE wk (regroupParts Cat ws na nb (some yb)) (NVal.comp (wholeDim dimE wk) Va Vb) (sa * sb) := by
  unfold regroupParts
  split
  · next Δ t T hΔ ht hT =>
    cases hT
    split_ifs with h0
    · obtain ⟨v, -, hf, -⟩ := oka.1 Δ hΔ
      obtain ⟨ip, -, ts, -⟩ := okb.2.2 t ht
      have hty := Disc.term_typed (plusKinds Cat ws) Δ v
      have htt : (Disc.term (plusKinds Cat ws) Δ).tgt (plusKinds Cat ws) = t.src (plusKinds Cat ws) := by
        rw [hty.2.2, hf, hw, ts]
      have hc := valOK_comp (d1 Δ hΔ) (p2 t ht) hV htt
      have e : Term.Equiv (plusKinds Cat ws) (.comp (Disc.term (plusKinds Cat ws) Δ) t) (Disc.term (plusKinds Cat ws) Δ) := by
        refine .trans (.comp_right _ (InPort.zero_equiv ip h0.1).1) ?_
        rw [← htt]
        exact .comp_id _
      have hd := hc.of_equiv' e
      refine ⟨fun Δ' e' => ?_, fun bb e' => ?_, fun t' e' => by cases e'⟩
      · cases e'; exact hd
      · cases e'; exact valOK_unit_right hd
    · exact comp_val hok p1 b2 hV
  · exact comp_val hok p1 b2 hV

/-- **A local tensor followed by a cup placed in its target is one local tensor**: its value is that of the local tensor
followed by the cup beside identities. -/
theorem valOK_cupPiece (h : PieceHyps Cat ws dimE) {a : Piece P} {V : NVal} {s : ℂ} (n : ℕ) (X : Word)
    (hX : Cat.Listed X)
    (hc : ValOK Cat ws dimE wk (.comp (.atom a) (frontCup (plusKinds Cat ws) n a.tgt X)) V s) :
    ValOK Cat ws dimE wk (.atom (cupPiece Cat ws a n X)) V s := by
  obtain ⟨pd, -, rd⟩ := hc
  have hv := kindsVal_pieceVal (pw := Cat.plusProgram ws) Cat ws
  obtain ⟨ca, las, lat⟩ := pd.1 a (by simp [Term.parts])
  have lT : Cat.Listed a.tgt := lat
  have lTk : Cat.Listed (a.tgt.take n) := fun x hx => lT x (List.mem_of_mem_take hx)
  have lTd : Cat.Listed (a.tgt.drop n) := fun x hx => lT x (List.mem_of_mem_drop hx)
  have lXd : Cat.Listed (WordNode.dualWord X) := by simpa using hX
  have i1 := cden_idPorts h (leafPorts Cat ws (a.tgt.take n))
  rw [pws_leafPorts _ lTk] at i1
  have i2 := cden_idPorts h (leafPorts Cat ws (a.tgt.drop n))
  rw [pws_leafPorts _ lTd] at i2
  have u := cden_cupPorts h (leafPorts Cat ws X)
  rw [pws_leafPorts _ hX] at u
  have hcd := cden_comp (dimE := dimE) ca (cden_tensor i1 (cden_tensor u i2))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hv.tgt, plusKinds])
    (h.dfits (by rw [hv.tgt]; exact lT))
  have hs : (NVal.comp dimE (pieceVal (Cat.plusProgram ws) a) (NVal.tensor (NVal.idOn (a.tgt.take n))
      (NVal.tensor (NVal.cupOf X) (NVal.idOn (a.tgt.drop n))))).src = (cupPiece Cat ws a n X).src := by
    simp [NVal.comp, hv.src, cupPiece, plusKinds]
  have ht : (NVal.comp dimE (pieceVal (Cat.plusProgram ws) a) (NVal.tensor (NVal.idOn (a.tgt.take n))
      (NVal.tensor (NVal.cupOf X) (NVal.idOn (a.tgt.drop n))))).tgt = (cupPiece Cat ws a n X).tgt := by
    simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, cupPiece]
  have lps : Cat.Listed (cupPiece Cat ws a n X).src := las
  have lpt : Cat.Listed (cupPiece Cat ws a n X).tgt := by simp [cupPiece, lTk, lTd, hX, lXd]
  refine ⟨partsDen_atom Cat ws (pieceVal_cden hcd hs ht) lps lpt, trivial, rd.of_eqOn_datum ?_⟩
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor
    (pieceVal_ok Cat ws h _ _ (pieceDen_cup h hX)) (NVal.EqOn.refl _))) (by
      have e := hv.tgt a
      have e' := hv.src ((plusKinds Cat ws).cup X)
      rw [(plusKinds Cat ws).src_cup] at e'
      simp only [plusKinds] at e
      simp [Term.val, frontCup, NVal.tensor, NVal.idOn, e, e'])).trans ?_
  exact (pieceVal_eqOn hcd hs ht (h.dfits (hs ▸ lps)) (h.dfits (ht ▸ lpt))).symm

variable {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {m : ℕ} {r : Record}

/-- **The value of the discs of the nodes** (Lemma 14.43, the expansion along its discs has the value of `D⁺`):
for every node of the expressions, the composite of its disc, of the discs and legs it puts into a construction
(C1), and of its local tensor in its port, denotes a value which reads the value of the node, with the scalars
below it taken out. -/
theorem nodes_val (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) :
    ∀ i, i < r.exprs.length →
      NodeValOK Cat r.program dimE wk (Record.partsAt Cat leg K r i) (nodeValue K r i) (r.scaleBelow K i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hV := nodeValue_eq K r i hi
  have hS : r.scaleBelow K i = _ := congrArg (fun l => (l.map K.const).prod) (scalarsBelow_eq r i hi)
  have hL := exprLegs_eq K r i hi
  obtain ⟨src, tgt, hLi, hws, hwt, hin⟩ := H.typed i hi
  have hNB := H.below _ (List.getElem_mem hi)
  have hP := H.pieces
  have KD := H.laws.dims
  have hok := parts_ok H hnc i hi src tgt hLi
  rw [hLi] at hL
  rw [partsAt_eq Cat leg K r i hi] at hok ⊢
  have hSp := H.spells _ (List.getElem_mem hi)
  rw [hV] at hws hwt
  rw [hV]
  rw [hS]
  generalize hei : r.exprs[i] = e at hL hNB hok hws hwt hSp
  cases e with
  | fixed t s g =>
      simp only [nodeParts] at hok ⊢
      split
      · next x hx =>
        obtain ⟨kk, hk, hd⟩ := cden_occSelAt hP H.legs i 0 hx (fun kk e => Cat.fixed_words _ _ _ kk e)
          (hP.flatW_listed _) (hP.flatW_listed _)
        have hr : (ENode.value K r.program (fun j => if j < i then nodeValue K r j else NVal.unit) (.fixed t s g)).ReadsN
            dimE wk ((ENode.scalars (fun j => if j < i then r.scalarsBelow j else []) (.fixed t s g)).map K.const).prod
            (couponVal kk (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g))) := by
          simp only [ENode.value]
          refine ⟨by simp [couponVal, flatW_eq KD.wl], by simp [couponVal, flatW_eq KD.wl], ?_⟩
          simpa [ENode.scalars] using H.laws.fixed t _ _ kk hk
        have ha := valOK_atom (ws := r.program) hP (a := localPiece x _ _) hd rfl rfl (hP.flatW_listed _)
          (hP.flatW_listed _) hr
        refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
        · cases e; exact valOK_local hP ha (hP.flatW_listed _)
        · cases e; exact valOK_unit_right (valOK_local hP ha (hP.flatW_listed _))
        · cases e; exact ha
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | fixedMap t s g =>
      simp only [nodeParts] at hok ⊢
      split
      · next x hx =>
        obtain ⟨kk, hk, hd⟩ := cden_occSelAt hP H.legs i 0 hx (fun kk e => Cat.fixed_words _ _ _ kk e)
          (hP.flatW_listed _) (hP.flatW_listed _)
        have hr : (ENode.value K r.program (fun j => if j < i then nodeValue K r j else NVal.unit) (.fixedMap t s g)).ReadsN
            dimE wk ((ENode.scalars (fun j => if j < i then r.scalarsBelow j else []) (.fixedMap t s g)).map K.const).prod
            (couponVal kk (Cat.flatW (legWord r.program s)) (Cat.flatW (legWord r.program g))) := by
          simp only [ENode.value]
          refine ⟨by simp [couponVal, flatW_eq KD.wl], by simp [couponVal, flatW_eq KD.wl], ?_⟩
          simpa [ENode.scalars] using H.laws.fixed t _ _ kk hk
        have ha := valOK_atom (ws := r.program) hP (a := localPiece x _ _) hd rfl rfl (hP.flatW_listed _)
          (hP.flatW_listed _) hr
        refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
        · cases e; exact valOK_local hP ha (hP.flatW_listed _)
        · cases e; exact valOK_unit_right (valOK_local hP ha (hP.flatW_listed _))
        · cases e; exact ha
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | cup p =>
      have hp : p < r.program.length := hNB
      have hX := hP.flatW_listed (r.program.word p)
      have hc := cden_cupPorts hP (leafPorts Cat r.program (Cat.flatW (r.program.word p)))
      rw [pws_leafPorts _ hX] at hc
      have hr : (NVal.cupOf (r.program.word p)).ReadsN dimE wk 1 (NVal.cupOf (Cat.flatW (r.program.word p))) := by
        rw [flatW_eq KD.wl]; exact readsN_cupOf _
      have ha := valOK_atom (ws := r.program) hP (a := (plusKinds Cat r.program).cup (Cat.flatW (r.program.word p)))
        hc rfl rfl (by simp [plusKinds]) (by
          simp only [plusKinds, PlusCatalogue.listed_append]
          refine ⟨hX, fun a ha => ?_⟩
          simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
          obtain ⟨b, hb, rfl⟩ := ha
          exact (Cat.letters_dual b (hX b hb))) hr
      simp only [nodeParts, ENode.value, ENode.scalars, List.map_nil, List.prod_nil]
      refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
      · cases e; exact ha
      · cases e; exact valOK_unit_right ha
      · cases e; exact ha
  | ident p =>
      have hX := hP.flatW_listed (r.program.word p)
      have hr : (NVal.idOn (r.program.word p)).ReadsN dimE wk 1 (NVal.idOn (Cat.flatW (r.program.word p))) := by
        rw [flatW_eq KD.wl]; exact readsN_idOn _
      have hi1 : ValOK Cat r.program dimE wk (.ident (Cat.flatW (r.program.word p))) (NVal.idOn (r.program.word p)) 1 :=
        ⟨partsDen_ident Cat r.program hX, trivial, hr⟩
      simp only [nodeParts, ENode.value, ENode.scalars, List.map_nil, List.prod_nil]
      refine ⟨(fun Δ e => by cases e), fun b e => ?_, fun t' e => ?_⟩
      · cases e; exact valOK_unit_right hi1
      · cases e; exact hi1
  | scalar c0 a =>
      simp only [ENode.legs] at hL
      by_cases ha : a < i
      · simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, List.map_cons, List.prod_cons]
        obtain ⟨h1, h2, h3⟩ := ih a ha (by omega)
        refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
        · obtain ⟨p1, p2, p3⟩ := h1 Δ e; exact ⟨p1, p2, readsN_smul _ p3⟩
        · obtain ⟨p1, p2, p3⟩ := h2 b e; exact ⟨p1, p2, readsN_smul _ p3⟩
        · obtain ⟨p1, p2, p3⟩ := h3 t' e; exact ⟨p1, p2, readsN_smul _ p3⟩
      · rw [if_neg ha] at hL; cases hL
  | juxt a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, -⟩ := hL
      obtain ⟨ha, -⟩ := envSome' hx
      obtain ⟨hb, -⟩ := envSome' hy
      obtain ⟨d1, b1, -⟩ := ih a ha (by omega)
      obtain ⟨d2, b2, -⟩ := ih b hb (by omega)
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, if_pos hb, List.map_append, List.prod_append]
      refine ⟨fun Δ e => ?_, fun bb e => ?_, fun t' e => by cases e⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        exact (valOK_tensor (d1 da hda) (d2 db hdb)).of_equiv' (.tensor_right _ (.symm (.tensor_unit _)))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bbb, hbb, rfl⟩ := e
        have := valOK_tensor (b1 ba hba) (b2 bbb hbb)
        exact this.of_equiv' (.symm (Body.term_append_equiv _ ba bbb))
  | mtensor a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, -⟩ := hL
      obtain ⟨ha, -⟩ := envSome' hx
      obtain ⟨hb, -⟩ := envSome' hy
      obtain ⟨d1, b1, p1⟩ := ih a ha (by omega)
      obtain ⟨d2, b2, p2⟩ := ih b hb (by omega)
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, if_pos hb, List.map_append, List.prod_append]
      refine ⟨fun Δ e => ?_, fun bb e => ?_, fun t' e => ?_⟩
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        exact (valOK_tensor (d1 da hda) (d2 db hdb)).of_equiv' (.tensor_right _ (.symm (.tensor_unit _)))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bbb, hbb, rfl⟩ := e
        exact (valOK_tensor (b1 ba hba) (b2 bbb hbb)).of_equiv' (.symm (Body.term_append_equiv _ ba bbb))
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨pa, hpa, pb, hpb, rfl⟩ := e
        exact valOK_tensor (p1 pa hpa) (p2 pb hpb)
  | apply mm a =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, hxy⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hm, hym⟩ := envSome' hy
      split_ifs at hxy with hw
      have hcomp : (nodeValue K r a).tgt = (nodeValue K r mm).src := by
        obtain ⟨sa, ta, hLa, -, hta, -⟩ := H.typed a (by omega)
        obtain ⟨sm, tm, hLm, hsm, -, -⟩ := H.typed mm (by omega)
        rw [hLa, Option.some.injEq] at hxa
        rw [hLm, Option.some.injEq] at hym
        subst hxa hym
        rw [← hta, ← hsm]; exact hw
      obtain ⟨-, -, p1⟩ := ih a ha (by omega)
      obtain ⟨-, b2, -⟩ := ih mm hm (by omega)
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, if_pos hm, List.map_append, List.prod_append]
      simp only [nodeParts, if_pos ha, if_pos hm] at hok
      rw [KD.dim]
      exact comp_val hok p1 b2 hcomp
  | mcomp a b =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, y, hy, hxy⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hb, hyb⟩ := envSome' hy
      split_ifs at hxy with hw
      have hcomp : (nodeValue K r a).tgt = (nodeValue K r b).src := by
        obtain ⟨sa, ta, hLa, -, hta, -⟩ := H.typed a (by omega)
        obtain ⟨sb, tb, hLb, hsb, -, -⟩ := H.typed b (by omega)
        rw [hLa, Option.some.injEq] at hxa
        rw [hLb, Option.some.injEq] at hyb
        subst hxa hyb
        rw [← hta, ← hsb]; exact hw
      obtain ⟨d1, -, p1⟩ := ih a ha (by omega)
      obtain ⟨-, b2, p2⟩ := ih b hb (by omega)
      have oka := parts_ok H hnc a (by omega) _ _ hxa
      have okb := parts_ok H hnc b (by omega) _ _ hyb
      have hw' : discLetters Cat r.program x.2 = discLetters Cat r.program y.1 := by
        unfold discLetters
        rw [pws_ports hP KD.wl _ (fun it h => inprog H a (by omega) x hxa it (List.mem_append_right _ h)),
          pws_ports hP KD.wl _ (fun it h => inprog H b (by omega) y hyb it (List.mem_append_left _ h)), hw]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hxy).symm
      have hokc := comp_ok Cat r.program oka okb hw'
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, if_pos hb, List.map_append, List.prod_append,
        hyb, Option.map_some]
      rw [KD.dim]
      exact regroup_val oka okb hw' hokc d1 p1 p2 b2 hcomp
  | placeCup p a n =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, c, hc, hxc⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨hsplit, hlen⟩ := splitItems_spec r.program n x.2 c hc
      obtain ⟨sa, ta, hLa, -, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hxa
      subst hxa
      dsimp only at hsplit
      have hin1 : ∀ it ∈ c.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ c.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
          discLetters Cat r.program l = expandW wk (itemsWord r.program l) := fun l hl => by
        rw [show discLetters Cat r.program l = Cat.pws r.program (Cat.ports r.program l) from rfl,
          pws_ports hP KD.wl l hl, flatW_eq KD.wl]
      have hVa : (nodeValue K r a).tgt = itemsWord r.program c.1 ++ itemsWord r.program c.2 := by
        rw [← hta, hsplit, itemsWord_append]
      have OkA := parts_ok H hnc a (by omega) _ _ hLa
      obtain ⟨d1, -, p1⟩ := ih a ha (by omega)
      have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program n la.2) = some c := by
        rw [hLa]; exact hc
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, hlegs]
      rw [← hlen]
      have hX : Cat.flatW (r.program.word p) = expandW wk (r.program.word p) := flatW_eq KD.wl _
      have hp : p < r.program.length := hNB
      have hNBk : cupBlocksW Cat r.program p (Record.gapPlan Cat K r) ≠ [] := by
        intro h0
        have := cupBlocksW_flatten (Cat := Cat) H.back hp (Record.gapPlan Cat K r)
        rw [h0] at this
        have hn := refsCut_ne_nil (Cat := Cat) (ws := r.program) (p + 1) p false
          (wrapCuts (Cat.flatW (r.program.word p)).length 0
            (Record.gapPlan Cat K r ++ (Record.gapPlan Cat K r).map ((Cat.flatW (r.program.word p)).length + ·)))
        simp only [cupBlocksW, List.map_eq_nil_iff] at h0
        exact hn h0
      have hBl : cupBlocks Cat r.program p (Record.gapPlan Cat K r) =
          (cupBlocksW Cat r.program p (Record.gapPlan Cat K r)).map (expandW wk) := cupBlocks_eq_map KD.wl p _
      have hFl := cupBlocksW_flatten (Cat := Cat) H.back hp (Record.gapPlan Cat K r)
      have hXc : ∀ X ∈ (cupBlocksW Cat r.program p (Record.gapPlan Cat K r)).map (expandW wk),
          ∀ w ∈ X, ¬ (plusKinds Cat r.program).colour w := by
        intro X hX' w hw
        have hw' : w ∈ Cat.flatW (r.program.word p) := by
          rw [hX, ← hFl, expandW_flatten_map]
          exact List.mem_flatten.mpr ⟨X, hX', hw⟩
        have htg : tgt = c.1 ++ [Item.node p false, Item.node p true] ++ c.2 := (Prod.mk.inj hxc).2.symm
        have e1 : discLetters Cat r.program [Item.node p false] = Cat.flatW (r.program.word p) := by
          show Cat.pws r.program (Cat.ports r.program [Item.node p false]) = _
          rw [pws_ports_node hp false]; rfl
        refine hnc i src tgt hLi w ?_
        rw [discLetters_append, htg, discLetters_append, discLetters_append, discLetters_cons, e1]
        simp [hw']
      refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => ?_⟩
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨da, hda, rfl⟩ := e
        obtain ⟨v1, -, f1, pl1⟩ := OkA.1 da hda
        have hpos := pl1 c.1 c.2 hsplit
        have hf : Disc.front (plusKinds Cat r.program) da =
            expandW wk (itemsWord r.program c.1) ++ expandW wk (itemsWord r.program c.2) := by
          rw [f1, hsplit, discLetters_append, hLe _ hin1, hLe _ hin2]
        rw [hLe _ hin1] at hpos ⊢
        rw [hBl]
        have := valOK_insertCups hP KD.wl _ hNBk da _ _ _ _ (d1 da hda) v1 hVa hf hpos hXc
        rwa [hFl] at this
      · simp only [Option.map_eq_some_iff] at e
        obtain ⟨da, hda, rfl⟩ := e
        obtain ⟨v1, -, f1, pl1⟩ := OkA.1 da hda
        have hpos := pl1 c.1 c.2 hsplit
        have hf : Disc.front (plusKinds Cat r.program) da =
            expandW wk (itemsWord r.program c.1) ++ expandW wk (itemsWord r.program c.2) := by
          rw [f1, hsplit, discLetters_append, hLe _ hin1, hLe _ hin2]
        rw [hLe _ hin1] at hpos ⊢
        rw [hBl]
        have := valOK_insertCups hP KD.wl _ hNBk da _ _ _ _ (d1 da hda) v1 hVa hf hpos hXc
        rw [hFl] at this
        exact valOK_unit_right this
      · simp only [Option.bind_eq_some_iff] at e
        obtain ⟨t0, ht0, e⟩ := e
        obtain ⟨-, -, -, g0⟩ := OkA.2.2 t0 ht0
        cases t0 with
        | ident w =>
            simp only [portCup, Option.some.injEq] at e
            subst e
            have htgt : (Term.ident w : Term Letter (Piece P)).tgt (plusKinds Cat r.program) =
                expandW wk (itemsWord r.program c.1) ++ expandW wk (itemsWord r.program c.2) := by
              rw [g0, hsplit, discLetters_append, hLe _ hin1, hLe _ hin2]
            have := valOK_insert hP KD.wl (p1 _ ht0) _ _ (r.program.word p) hVa htgt
            have e2 := Term.Equiv.id_comp' (K := plusKinds Cat r.program)
              (frontCup (plusKinds Cat r.program) (expandW wk (itemsWord r.program c.1)).length w
                (expandW wk (r.program.word p))) (src_frontCup _ _ _ _)
            simp only [Term.tgt] at this
            rw [hLe _ hin1, hX]
            exact this.of_equiv' e2
        | _ => simp [portCup] at e
  | close a n p =>
      replace hL := hL.symm
      obtain ⟨la, cc, dd, hla, hcc, hdd, hw⟩ := legs_close' hL
      obtain ⟨ha, hxa⟩ := envSome' hla
      obtain ⟨hs1, hlen⟩ := splitItems_spec r.program n la.2 cc hcc
      obtain ⟨hs2, -⟩ := splitItems_spec r.program _ cc.2 dd hdd
      obtain ⟨sa, ta, hLa, -, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hxa
      subst hxa
      dsimp only at hs1
      have hp : p < r.program.length := hNB
      have hinx : ∀ l : List Item, (∀ it ∈ l, it ∈ ta) → ∀ it ∈ l, it.InProgram r.program :=
        fun l hl it h => hina it (List.mem_append_right _ (hl it h))
      have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
          discLetters Cat r.program l = expandW wk (itemsWord r.program l) := fun l hl => by
        rw [show discLetters Cat r.program l = Cat.pws r.program (Cat.ports r.program l) from rfl,
          pws_ports hP KD.wl l hl, flatW_eq KD.wl]
      have i1 := hinx cc.1 (fun it h => by rw [hs1]; simp [h])
      have i3 := hinx dd.2 (fun it h => by rw [hs1, hs2]; simp [h])
      have hVa : (nodeValue K r a).tgt = itemsWord r.program cc.1 ++ (r.program.word p ++
          (WordNode.dualWord (r.program.word p) ++ itemsWord r.program dd.2)) := by
        rw [← hta, hs1, hs2, itemsWord_append, itemsWord_append, hw]; simp
      have OkA := parts_ok H hnc a (by omega) _ _ hLa
      obtain ⟨d1, -, -⟩ := ih a ha (by omega)
      have hlegs : ((r.exprLegs K a).bind fun la => (splitItems r.program n la.2).bind fun c =>
          (splitItems r.program (2 * (r.program.word p).length) c.2).map fun d => (c, d)) = some (cc, dd) := by
        rw [hLa]; simp [hcc, hdd]
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, hlegs]
      split
      · rename_i da cd' hda hcd'
        cases hcd'
        obtain ⟨v1, -, f1, -⟩ := OkA.1 da hda
        have hT := (Disc.term_typed _ da v1).2.2
        have htgt : (Disc.term (plusKinds Cat r.program) da).tgt (plusKinds Cat r.program) =
            expandW wk (itemsWord r.program cc.1) ++ (expandW wk (r.program.word p) ++
              WordNode.dualWord (expandW wk (r.program.word p))) ++ expandW wk (itemsWord r.program dd.2) := by
          rw [hT, f1, hs1, hs2, discLetters_append, discLetters_append, hLe _ i1, hLe _ i3,
            hLe _ (hinx dd.1 (fun it h => by rw [hs1, hs2]; simp [h])), hw, expandW_app, expandW_dual]
          simp
        have := valOK_close hP KD.wl (d1 da hda) _ _ _ hp rfl hVa htgt
        rw [KD.dim, ← hlen]
        refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => by cases e⟩
        · cases e
          simp only [Disc.term]
          rw [hLe _ i1, hLe _ i3, flatW_eq KD.wl]
          exact this
        · cases e
          simp only [Disc.term]
          rw [hLe _ i1, hLe _ i3, flatW_eq KD.wl]
          exact valOK_unit_right this
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | transport _ _ _ => simp only [nodeParts]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | detached t w =>
      rcases hlt : t.items with _ | l
      · simp [ENode.legs, hlt] at hL
      simp only [ENode.legs, hlt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      obtain ⟨hsrc, hrest⟩ := H.laws.detached r.program t w
      simp only [nodeParts, hsrc] at hok ⊢
      split
      · next Δ hΔ =>
        have hc : ∀ a ∈ Cat.pws r.program (Cat.ports r.program (dualItems l)), ¬ (plusKinds Cat r.program).colour a :=
          fun a ha => hnc i _ _ hLi a (by rw [discLetters_append]; exact List.mem_append_right _ ha)
        have hsp := hSp t w rfl
        obtain ⟨tm, htm, hinc, hv, -, -, hden, heq⟩ := detached_ok leg KD.wl hP H.legs H.back
          (kindsVal_pieceVal Cat r.program) (pieceVal_ok Cat r.program hP) H.laws.pass hΔ hNB hsp hlt hc
        have hinl : ∀ it ∈ dualItems l, it.InProgram r.program := fun it h => hin it (List.mem_append_right _ h)
        have hR := hrest hinc l tm hlt hsp (by simpa [ENode.value] using hwt.symm) htm
        have hpm := ports_map hP (dualItems l) hinl
        rw [hpm] at heq
        have hYt : (Cat.portWords r.program (dualItems l)).flatten = expandW wk (itemsWord r.program (dualItems l)) := by
          rw [← hpm, ← pws_eq, pws_ports hP KD.wl _ hinl, flatW_eq KD.wl]
        have hpd : PartsDen Cat r.program (Disc.term (plusKinds Cat r.program) Δ) :=
          ⟨fun a ha => by
            obtain ⟨N, hN⟩ := hden.1 a ha
            exact ⟨pieceVal_cden hN.1 hN.2.1 hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2⟩, hden.2⟩
        have hrd : (ENode.value K r.program (fun j => if j < i then nodeValue K r j else NVal.unit) (.detached t w)).ReadsN
            dimE wk ((ENode.scalars (fun j => if j < i then r.scalarsBelow j else []) (.detached t w)).map K.const).prod
            (Cat.phiV dimE (K.wire w) tm (Cat.portWords r.program (dualItems l))) := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [ENode.value]
            rw [hsrc, ← flatW_eq KD.wl]
            simp [NVal.comp, couponVal, PlusCatalogue.flatW, PlusCatalogue.phiV, optVal]
            split <;> rfl
          · simp only [ENode.value]
            rw [show (K.detached t r.program w).tgt = itemsWord r.program (dualItems l) by simpa [ENode.value] using hwt.symm,
              ← hYt]
            simp [NVal.comp, NVal.tensor, PlusCatalogue.phiV, idPortsV_tgt]
            unfold optVal; split <;> rfl
          · simpa [ENode.value, ENode.scalars, Record.scaleBelow] using hR
        have hval : ValOK Cat r.program dimE wk (Disc.term (plusKinds Cat r.program) Δ)
            (ENode.value K r.program (fun j => if j < i then nodeValue K r j else NVal.unit) (.detached t w))
            ((ENode.scalars (fun j => if j < i then r.scalarsBelow j else []) (.detached t w)).map K.const).prod :=
          ⟨hpd, (Disc.term_typed _ Δ hv).1, hrd.of_eqOn_datum heq.symm⟩
        refine ⟨fun Δ' e => ?_, fun b e => ?_, fun t' e => by cases e⟩
        · cases e; exact hval
        · cases e; exact valOK_unit_right hval
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | bend a k =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, c, hc, -⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      obtain ⟨sa, ta, hLa, hsa, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hxa
      subst hxa
      obtain ⟨hsplit, hlen⟩ := splitItems_spec r.program k sa c hc
      have hin1 : ∀ it ∈ c.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ c.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
          discLetters Cat r.program l = expandW wk (itemsWord r.program l) := fun l hl => by
        rw [show discLetters Cat r.program l = Cat.pws r.program (Cat.ports r.program l) from rfl,
          pws_ports hP KD.wl l hl, flatW_eq KD.wl]
      have hVs : (nodeValue K r a).src = itemsWord r.program c.1 ++ itemsWord r.program c.2 := by
        rw [← hsa, hsplit, itemsWord_append]
      obtain ⟨d1, -, -⟩ := ih a ha (by omega)
      have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program k la.1) = some c := by
        rw [hLa]; exact hc
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, hlegs]
      rw [← hlen]
      split
      · rename_i da c' hda hc'
        cases hc'
        set Y := itemsWord r.program c.1 with hYdef
        set Z := itemsWord r.program c.2 with hZdef
        have hX : discLetters Cat r.program (dualItems c.1) = expandW wk (WordNode.dualWord Y) := by
          rw [hLe _ (inProgram_dualItems_disc r.program c.1 hin1), itemsWord_dualItems_disc]
        rw [hX, hLe _ hin2]
        have cu := valOK_cupAtom hP KD.wl (WordNode.dualWord Y)
        have iZ := valOK_ident (Cat := Cat) (ws := r.program) (dimE := dimE) (U := Z) (hP.listedE KD.wl Z)
        have iX := valOK_ident (Cat := Cat) (ws := r.program) (dimE := dimE) (U := WordNode.dualWord Y)
          (hP.listedE KD.wl _)
        have i0 := valOK_ident (Cat := Cat) (ws := r.program) (dimE := dimE) (U := []) (hP.listedE KD.wl [])
        have l1 := valOK_tensor cu iZ
        have l2 := valOK_tensor iX (valOK_tensor (d1 da hda) i0)
        have hsrcD : (Disc.term (plusKinds Cat r.program) da).src (plusKinds Cat r.program) = expandW wk (Y ++ Z) := by
          rw [← Term.val_src (d := dimE) (kindsVal_pieceVal (pw := Cat.plusProgram r.program) Cat r.program),
            (d1 da hda).2.2.1, hVs]
        have hcomp := valOK_comp l1 l2
          (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hVs, dualWord_dualWord_disc])
          (by simp only [Term.src, Term.tgt, hsrcD]
              simp [plusKinds, expandW_app, expandW_dual, dualWord_dualWord_disc,
                show expandW wk ([] : Word) = [] from rfl])
        have eB := bendIn_eqOn (wholeDim dimE wk) (nodeValue K r a) Y Z hVs
        have eU : NVal.EqOn (wholeDim dimE wk)
            (NVal.comp (wholeDim dimE wk) ((NVal.cupOf (WordNode.dualWord Y)).tensor (NVal.idOn Z))
              ((NVal.idOn (WordNode.dualWord Y)).tensor (nodeValue K r a)))
            (NVal.comp (wholeDim dimE wk) ((NVal.cupOf (WordNode.dualWord Y)).tensor (NVal.idOn Z))
              ((NVal.idOn (WordNode.dualWord Y)).tensor ((nodeValue K r a).tensor (NVal.idOn [])))) :=
          NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.tensor_unit_eqOn _).symm)
            (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hVs, dualWord_dualWord_disc])
        have hval := (hcomp.scale_eq (show 1 * 1 * (1 * (r.scaleBelow K a * 1)) =
            (List.map K.const (r.scalarsBelow a)).prod by simp [Record.scaleBelow])).of_eqOn_kit (eB.trans eU)
        refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => by cases e⟩
        · cases e
          exact hval
        · cases e
          exact valOK_unit_right hval
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotMap tR tL j k =>
      simp only [nodeParts] at hok ⊢
      split
      · next Δ hΔ =>
        have hJ : ∀ S T, r.exprLegs K j = some (S, T) → ∀ Δ',
            (if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩).disc = some Δ' →
            Δ'.Valid (plusKinds Cat r.program) ∧ Δ'.port = discLetters Cat r.program S ∧
            Disc.front (plusKinds Cat r.program) Δ' = discLetters Cat r.program T ∧
            ∀ c₁ c₂, T = c₁ ++ c₂ → Δ'.Placeable (plusKinds Cat r.program) (discLetters Cat r.program c₁).length := by
          intro S T hS Δ' e
          by_cases hj : j < i
          · rw [if_pos hj] at e; exact (parts_ok H hnc j (by omega) S T hS).1 Δ' e
          · rw [if_neg hj] at e; cases e
        have hJv : ∀ Δ', (if j < i then Record.partsAt Cat leg K r j else ⟨none, none, none⟩).disc = some Δ' →
            TermDen (Cat := Cat) (ws := r.program) (Disc.term (plusKinds Cat r.program) Δ') ∧
            (nodeValue K r j).ReadsN dimE wk (r.scaleBelow K j)
              (Term.val dimE (pieceVal (Cat.plusProgram r.program)) (Disc.term (plusKinds Cat r.program) Δ')) := by
          intro Δ' e
          by_cases hj : j < i
          · rw [if_pos hj] at e
            obtain ⟨d1, -, -⟩ := ih j hj (by omega)
            obtain ⟨pd, -, rd⟩ := d1 Δ' e
            exact ⟨⟨fun a ha => ⟨_, (pd.1 a ha).1, (kindsVal_pieceVal Cat r.program).src a,
              (kindsVal_pieceVal Cat r.program).tgt a, (pd.1 a ha).2.1, (pd.1 a ha).2.2⟩, pd.2⟩, rd⟩
          · rw [if_neg hj] at e; cases e
        obtain ⟨hden, hrd⟩ := rotMap_value H hnc hrot.1 hrot.2.1 hrot.2.2 hi hei hJ hJv Δ hΔ
        have hV' := nodeValue_eq K r i hi
        have hS' : r.scaleBelow K i = _ := congrArg (fun l => (l.map K.const).prod) (scalarsBelow_eq r i hi)
        rw [hei] at hV' hS'
        rw [← hV', ← hS']
        have hpd : PartsDen Cat r.program (Disc.term (plusKinds Cat r.program) Δ) :=
          ⟨fun a ha => by
            obtain ⟨N, hN⟩ := hden.1 a ha
            exact ⟨pieceVal_cden hN.1 hN.2.1 hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2⟩, hden.2⟩
        have hval : ValOK Cat r.program dimE wk (Disc.term (plusKinds Cat r.program) Δ) (nodeValue K r i)
            (r.scaleBelow K i) :=
          ⟨hpd, (Disc.term_typed _ Δ (hok.1 Δ (by simp [hΔ, discParts])).1).1, hrd⟩
        refine ⟨fun Δ' e => ?_, fun b e => ?_, fun t' e => by cases e⟩
        · cases e; exact hval
        · cases e; exact valOK_unit_right hval
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotate a k =>
      replace hL := hL.symm
      unfold ENode.legs at hL
      simp only [Option.bind_eq_some_iff] at hL
      obtain ⟨x, hx, hxc⟩ := hL
      obtain ⟨ha, hxa⟩ := envSome' hx
      split_ifs at hxc with hx1
      simp only [Option.map_eq_some_iff] at hxc
      obtain ⟨c, hc, -⟩ := hxc
      obtain ⟨sa, ta, hLa, hsa, hta, hina⟩ := H.typed a (by omega)
      rw [hLa, Option.some.injEq] at hxa
      subst hxa
      obtain ⟨hsplit, hlen⟩ := splitItems_spec r.program k ta c hc
      dsimp only at hsplit hx1
      have hs0 : (nodeValue K r a).src = [] := by rw [← hsa, hx1]; rfl
      have hin1 : ∀ it ∈ c.1, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hin2 : ∀ it ∈ c.2, it.InProgram r.program := fun it h => hina it (by rw [hsplit]; simp [h])
      have hLe : ∀ l : List Item, (∀ it ∈ l, it.InProgram r.program) →
          discLetters Cat r.program l = expandW wk (itemsWord r.program l) := fun l hl => by
        rw [show discLetters Cat r.program l = Cat.pws r.program (Cat.ports r.program l) from rfl,
          pws_ports hP KD.wl l hl, flatW_eq KD.wl]
      have hVa : (nodeValue K r a).tgt = itemsWord r.program c.1 ++ itemsWord r.program c.2 := by
        rw [← hta, hsplit, itemsWord_append]
      obtain ⟨d1, -, -⟩ := ih a ha (by omega)
      have hlegs : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some c := by
        rw [hLa]; exact hc
      simp only [nodeParts, ENode.value, ENode.scalars, if_pos ha, hlegs]
      rw [← hlen]
      split
      · rename_i da c' hda hc'
        cases hc'
        set L := itemsWord r.program c.1 with hLdef
        set L2 := itemsWord r.program c.2 with hL2def
        have hW := valOK_wrapItems hP KD.wl hLe c.1 da _ _ hin1 (d1 da hda) hs0
        rw [← hLdef] at hW
        have hX : Cat.Listed (expandW wk L) := hP.listedE KD.wl L
        have hcp := cden_capPorts hP (leafPorts Cat r.program (expandW wk L))
        rw [pws_leafPorts _ hX] at hcp
        have pa : ValOK Cat r.program dimE wk (.atom ⟨.pairing, Cat.capPorts r.program (leafPorts Cat r.program
            (expandW wk L)), WordNode.dualWord (expandW wk L) ++ expandW wk L, []⟩) (NVal.capOf L) 1 :=
          valOK_atom hP hcp rfl rfl (by rw [← expandW_dual, ← expandW_app]; exact hP.listedE KD.wl _) (by simp)
            (readsN_capOf L)
        have i0 := valOK_ident (Cat := Cat) (ws := r.program) (dimE := dimE) (U := []) (hP.listedE KD.wl [])
        have iR := valOK_ident (Cat := Cat) (ws := r.program) (dimE := dimE) (U := L2 ++ L) (hP.listedE KD.wl _)
        rw [expandW_app] at iR
        have lay := valOK_tensor i0 (valOK_tensor pa iR)
        have hWt : (Disc.term (plusKinds Cat r.program) (wrapItems Cat r.program da c.1)).tgt (plusKinds Cat r.program) =
            expandW wk (WordNode.dualWord L ++ (L ++ L2) ++ L) := by
          rw [← Term.val_tgt (d := dimE) (kindsVal_pieceVal (pw := Cat.plusProgram r.program) Cat r.program),
            hW.2.2.2.1]
          congr 1
          simp [NVal.insertOut, NVal.cupOf, hVa, dualWord_dualWord_disc]
        have hcomp := valOK_comp hW lay
          (by simp [NVal.insertOut, NVal.cupOf, NVal.tensor, NVal.idOn, NVal.capOf, hVa, dualWord_dualWord_disc])
          (by rw [hWt]; simp [Term.src, plusKinds, expandW_app, expandW_dual, show expandW wk ([] : Word) = [] from rfl])
        have e1 := insertOut_eqOn (wholeDim dimE wk) (nodeValue K r a) (NVal.cupOf (WordNode.dualWord L))
          (WordNode.dualWord L) L hs0 (by simp [NVal.cupOf, dualWord_dualWord_disc])
        have e2 := NVal.EqOn.comp e1 (NVal.unit_tensor_eqOn ((NVal.capOf L).tensor (NVal.idOn (L2 ++ L))))
          (by simp [NVal.insertOut, NVal.cupOf, NVal.tensor, NVal.idOn, NVal.capOf, hVa, dualWord_dualWord_disc])
        have e3 := NVal.comp_assoc_eqOn (d := wholeDim dimE wk) (NVal.cupOf (WordNode.dualWord L))
          ((NVal.idOn (WordNode.dualWord L)).tensor ((nodeValue K r a).tensor (NVal.idOn L)))
          ((NVal.capOf L).tensor (NVal.idOn (L2 ++ L)))
          (by simp [NVal.cupOf, NVal.tensor, NVal.idOn, hs0, dualWord_dualWord_disc])
          (by simp [NVal.tensor, NVal.idOn, NVal.capOf, hVa])
        have eR := rotateOut_eqOn (wholeDim dimE wk) (nodeValue K r a) L L2 hs0 hVa
        have hval := (hcomp.scale_eq (show r.scaleBelow K a * (1 * (1 * 1)) =
            (List.map K.const (r.scalarsBelow a)).prod by simp [Record.scaleBelow])).of_eqOn_kit (eR.trans (e2.trans e3).symm)
        rw [hLe _ hin1, hLe _ hin2]
        refine ⟨fun Δ e => ?_, fun b e => ?_, fun t' e => by cases e⟩
        · cases e
          exact hval
        · cases e
          exact valOK_unit_right hval
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e), (fun _ e => by cases e)⟩

end SymPlGH.Paper.Section14Composite
