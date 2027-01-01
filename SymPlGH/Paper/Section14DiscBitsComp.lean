module

public import SymPlGH.Paper.Section14DiscBitsBasic
public import SymPlGH.Paper.Section14CompositeNodesValid
public import SymPlGH.Paper.Section14CompositeNodesValue
public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths
public import SymPlGH.Paper.Section14RecordPlusClose
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# The marked wires of the composites, of the bends and of the regroupings (Section 14.10, Lemma 14.55)

The marked wires through the parts of a node of `D⁺′` are marked wires through the expansion of the node in the
expansion with a marker on every leg (`NodeBitsIncl`), activity kept. A map applied to a node and a composite of two
maps (the construction (C1), `compParts`) compose the markings of the local tensor in the port of the first and of the
discs and legs of the second; a regrouping of the front by a juxtaposition of identities passes the marking of the front
to the identities (`InPort.zero_equiv`); a bending of the first source letters into the front marks the cup of their
duals beside the identity of the rest of the port.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The parts of a node of `D⁺′` mark wires as the expansion of the node does**: its disc, the juxtaposition of its
construction (C1) and its local tensor in its port. -/
def NodeBitsIncl (np : NodeParts P) (ox : Option (CExpr P.R.signature)) : Prop :=
  (∀ Δ, np.disc = some Δ → ∃ x, ox = some x ∧ BitsIncl Cat ws (Disc.term (plusKinds Cat ws) Δ) x) ∧
    (∀ b, np.body = some b → ∃ x, ox = some x ∧ BitsIncl Cat ws (Body.term (plusKinds Cat ws) b) x) ∧
    ∀ t, np.port = some t → ∃ x, ox = some x ∧ BitsIncl Cat ws t x

theorem nodeBitsIncl_none (ox : Option (CExpr P.R.signature)) :
    NodeBitsIncl Cat ws (⟨none, none, none⟩ : NodeParts P) ox := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> cases h

/-! ## Composites and juxtapositions -/

/-- **The parts of a disc that is no local tensor in a port** mark wires as an expression does when its term does. -/
theorem nodeBitsIncl_discParts {Δ : Disc Letter (Piece P)} {x : CExpr P.R.signature}
    (h : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) Δ) x) : NodeBitsIncl Cat ws (discParts Δ) (some x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Δ' e; cases e; exact ⟨x, rfl, h⟩
  · intro b e; cases e; exact ⟨x, rfl, bitsIncl_tensor_nil Cat ws h⟩
  · intro t e; cases e

/-- **A composite of two nodes** (C1): the local tensor in the port of the first, then the discs and legs of the
second. -/
theorem nodeBitsIncl_compParts {na nm : NodeParts P} {oa om : Option (CExpr P.R.signature)}
    (ha : NodeBitsIncl Cat ws na oa) (hm : NodeBitsIncl Cat ws nm om) :
    NodeBitsIncl Cat ws (compParts Cat ws na nm) (oa.bind fun x => om.map fun y => .comp x y) := by
  unfold compParts
  rcases hp : na.port with _ | l
  · exact nodeBitsIncl_none Cat ws _
  rcases hb : nm.body with _ | b
  · exact nodeBitsIncl_none Cat ws _
  simp only
  split_ifs
  · obtain ⟨xa, rfl, ia⟩ := ha.2.2 l hp
    obtain ⟨xm, rfl, im⟩ := hm.2.1 b hb
    exact nodeBitsIncl_discParts Cat ws (bitsIncl_comp Cat ws ia im)
  · exact nodeBitsIncl_none Cat ws _

/-! ## A juxtaposition of identities passes every marking -/

/-- **A local tensor in its port without parts passes every marking** of the length of its source. -/
theorem termBits_inPort_zero : ∀ {t : Term Letter (Piece P)}, InPort (plusKinds Cat ws) t → t.atoms = 0 →
    ∀ b : List Bool, b.length = (t.src (plusKinds Cat ws)).length → termBits Cat ws t b b (b.any id)
  | _, .ident w, _, b, hb => ⟨rfl, hb, by simp⟩
  | _, .cup _, h, _, _ => by simp [Term.atoms] at h
  | _, .atom _ _, h, _, _ => by simp [Term.atoms] at h
  | _, .tensor (f := f) (g := g) hf hg, h, b, hb => by
      simp only [Term.atoms, Nat.add_eq_zero_iff] at h
      simp only [Term.src, List.length_append] at hb
      refine ⟨b.take (f.src (plusKinds Cat ws)).length, b.drop (f.src (plusKinds Cat ws)).length,
        b.take (f.src (plusKinds Cat ws)).length, b.drop (f.src (plusKinds Cat ws)).length, _, _,
        (List.take_append_drop _ _).symm, (List.take_append_drop _ _).symm,
        termBits_inPort_zero hf h.1 _ (by simp; omega), termBits_inPort_zero hg h.2 _ (by simp; omega), ?_⟩
      conv_lhs => rw [← List.take_append_drop (f.src (plusKinds Cat ws)).length b]
      simp only [List.any_append]


/-! ## The lengths and the activity of a marking -/

/-- **The pieces other than the local tensors read as many letters as their strings.** -/
def PiecesLen (t : Term Letter (Piece P)) : Prop :=
  ∀ a ∈ t.parts, a.kind ≠ .local → (runSrc (Cat.plusProgram ws) a.expr 0).length = a.src.length ∧
    (runTgt (Cat.plusProgram ws) a.expr 0).length = a.tgt.length

theorem piecesLen_comp {f g : Term Letter (Piece P)} :
    PiecesLen Cat ws (.comp f g) ↔ PiecesLen Cat ws f ∧ PiecesLen Cat ws g :=
  ⟨fun h => ⟨fun a ha => h a (by simp [Term.parts, ha]), fun a ha => h a (by simp [Term.parts, ha])⟩,
    fun h a ha => (List.mem_append.mp ha).elim (h.1 a) (h.2 a)⟩

theorem piecesLen_tensor {f g : Term Letter (Piece P)} :
    PiecesLen Cat ws (.tensor f g) ↔ PiecesLen Cat ws f ∧ PiecesLen Cat ws g :=
  ⟨fun h => ⟨fun a ha => h a (by simp [Term.parts, ha]), fun a ha => h a (by simp [Term.parts, ha])⟩,
    fun h a ha => (List.mem_append.mp ha).elim (h.1 a) (h.2 a)⟩

/-- **A piece that denotes its value reads as many letters as its strings.** -/
theorem piece_lengths {a : Piece P} (h : CDen (Cat.plusProgram ws) a.expr (pieceVal (Cat.plusProgram ws) a))
    (o : ℕ) : (runSrc (Cat.plusProgram ws) a.expr o).length = a.src.length ∧
      (runTgt (Cat.plusProgram ws) a.expr o).length = a.tgt.length := by
  obtain ⟨e, ps, he, -⟩ := h
  have := CExpr.Typed.lengths (X := P.X) (ws := Cat.plusProgram ws) ⟨e, ps, he⟩ o
  simpa [(pieceVal_spec (pw := Cat.plusProgram ws) a).1, (pieceVal_spec (pw := Cat.plusProgram ws) a).2] using this

theorem piecesLen_of_partsDen {t : Term Letter (Piece P)} (h : PartsDen Cat ws t) : PiecesLen Cat ws t :=
  fun a ha _ => piece_lengths Cat ws (h.1 a ha).1 0

/-- **The lists of a marking of a part have the lengths of its strings.** -/
theorem termBits_length : ∀ (t : Term Letter (Piece P)) {bs bt : List Bool} {act : Bool}, PiecesLen Cat ws t →
    termBits Cat ws t bs bt act →
      bs.length = (t.src (plusKinds Cat ws)).length ∧ bt.length = (t.tgt (plusKinds Cat ws)).length
  | .atom x, bs, bt, act, hp, h => by
      by_cases hx : x.kind = .local
      · simp only [termBits, hx, ite_true] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp [Term.src, Term.tgt, plusKinds]
      · rw [termBits_atom_of hx] at h
        have e1 := bitRel_length x.expr h 0
        have e2 := hp x (by simp [Term.parts]) hx
        simp only [Term.src, Term.tgt, plusKinds]
        exact ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩
  | .ident w, bs, bt, act, _, h => by
      obtain ⟨rfl, h1, -⟩ := h
      simp [Term.src, Term.tgt, h1]
  | .comp f g, bs, bt, act, hp, h => by
      obtain ⟨m, a₁, a₂, h1, h2, -⟩ := h
      exact ⟨(termBits_length f ((piecesLen_comp Cat ws).1 hp).1 h1).1,
        (termBits_length g ((piecesLen_comp Cat ws).1 hp).2 h2).2⟩
  | .tensor f g, bs, bt, act, hp, h => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, -⟩ := h
      have e1 := termBits_length f ((piecesLen_tensor Cat ws).1 hp).1 h1
      have e2 := termBits_length g ((piecesLen_tensor Cat ws).1 hp).2 h2
      simp only [Term.src, Term.tgt, List.length_append]
      omega

/-- **A marked letter at a side of an expression makes it active.** -/
theorem bitRel_act {n : ℕ} {S : CouponSignature n} {W : WordProgram} : ∀ (c : CExpr S) {bs bt : List Bool} {a : Bool},
    BitRel W c bs bt a → (bs.any id || bt.any id) = true → a = true
  | .occ _, _, _, _, h, hb => by
      obtain ⟨rfl, rfl, -⟩ := h
      simp at hb
  | .read _, _, _, _, h, hb => by obtain ⟨-, -, rfl⟩ := h; exact hb
  | .select _, _, _, _, h, hb => by obtain ⟨-, -, rfl⟩ := h; exact hb
  | .identity _, _, _, _, h, hb => by obtain ⟨-, -, rfl⟩ := h; exact hb
  | .cup _, _, _, _, h, hb => by obtain ⟨-, -, rfl⟩ := h; exact hb
  | .cap _, _, _, _, h, hb => by obtain ⟨-, -, rfl⟩ := h; exact hb
  | .table _ _ _, _, _, _, h, hb => by obtain ⟨-, rfl⟩ := h; exact hb
  | .comp f g, bs, bt, _, h, hb => by
      obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := h
      rcases Bool.or_eq_true_iff.mp hb with hb | hb
      · simp [bitRel_act f h1 (by simp [hb])]
      · simp [bitRel_act g h2 (by simp [hb])]
  | .tensor f g, _, _, _, h, hb => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := h
      simp only [List.any_append, Bool.or_eq_true_iff] at hb
      rcases hb with (hb | hb) | (hb | hb)
      · simp [bitRel_act f h1 (by simp [hb])]
      · simp [bitRel_act g h2 (by simp [hb])]
      · simp [bitRel_act f h1 (by simp [hb])]
      · simp [bitRel_act g h2 (by simp [hb])]

/-- **A marked letter at a side of a part makes it active.** -/
theorem termBits_act : ∀ (t : Term Letter (Piece P)) {bs bt : List Bool} {a : Bool},
    termBits Cat ws t bs bt a → (bs.any id || bt.any id) = true → a = true
  | .atom x, bs, bt, a, h, hb => by
      by_cases hx : x.kind = .local
      · simp only [termBits, hx, ite_true] at h
        obtain ⟨rfl, rfl, -⟩ := h
        simp at hb
      · rw [termBits_atom_of hx] at h
        exact bitRel_act x.expr h hb
  | .ident _, _, _, _, h, hb => by obtain ⟨-, -, rfl⟩ := h; exact hb
  | .comp f g, bs, bt, _, h, hb => by
      obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := h
      rcases Bool.or_eq_true_iff.mp hb with hb | hb
      · simp [termBits_act f h1 (by simp [hb])]
      · simp [termBits_act g h2 (by simp [hb])]
  | .tensor f g, _, _, _, h, hb => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := h
      simp only [List.any_append, Bool.or_eq_true_iff] at hb
      rcases hb with (hb | hb) | (hb | hb)
      · simp [termBits_act f h1 (by simp [hb])]
      · simp [termBits_act g h2 (by simp [hb])]
      · simp [termBits_act f h1 (by simp [hb])]
      · simp [termBits_act g h2 (by simp [hb])]

/-! ## Equal composites mark alike -/

theorem Term.Equiv.mem_parts {W A : Type} {K : Kinds W A} {t t' : Term W A} (e : Term.Equiv K t t') :
    ∀ a, a ∈ t.parts ↔ a ∈ t'.parts := by
  induction e with
  | refl _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun a => (ih a).symm
  | trans _ _ ih1 ih2 => exact fun a => (ih1 a).trans (ih2 a)
  | comp _ _ ihf ihg => intro a; simp only [Term.parts, List.mem_append, ihf a, ihg a]
  | tensor _ _ ihf ihg => intro a; simp only [Term.parts, List.mem_append, ihf a, ihg a]
  | comp_assoc => intro a; simp only [Term.parts, List.mem_append, or_assoc]
  | tensor_assoc => intro a; simp only [Term.parts, List.mem_append, or_assoc]
  | id_comp => intro a; simp [Term.parts]
  | comp_id => intro a; simp [Term.parts]
  | unit_tensor => intro a; simp [Term.parts]
  | tensor_unit => intro a; simp [Term.parts]
  | ident_append => intro a; simp [Term.parts]
  | interchange => intro a; simp only [Term.parts, List.mem_append]; tauto

theorem Term.Equiv.piecesLen {t t' : Term Letter (Piece P)} (e : Term.Equiv (plusKinds Cat ws) t t') :
    PiecesLen Cat ws t ↔ PiecesLen Cat ws t' :=
  ⟨fun h a ha => h a ((e.mem_parts a).2 ha), fun h a ha => h a ((e.mem_parts a).1 ha)⟩

/-- **Equal composites have the same markings**, when their pieces read as many letters as their strings. -/
theorem termBits_equiv {t t' : Term Letter (Piece P)} (e : Term.Equiv (plusKinds Cat ws) t t')
    (hp : PiecesLen Cat ws t) : ∀ bs bt a, termBits Cat ws t bs bt a ↔ termBits Cat ws t' bs bt a := by
  induction e with
  | refl _ => exact fun _ _ _ => Iff.rfl
  | symm e ih => exact fun bs bt a => (ih ((Term.Equiv.piecesLen Cat ws e).2 hp) bs bt a).symm
  | trans e1 _ ih1 ih2 =>
      exact fun bs bt a => (ih1 hp bs bt a).trans (ih2 ((Term.Equiv.piecesLen Cat ws e1).1 hp) bs bt a)
  | comp _ _ ihf ihg =>
      obtain ⟨hf, hg⟩ := (piecesLen_comp Cat ws).1 hp
      intro bs bt a
      constructor
      · rintro ⟨m, a₁, a₂, h1, h2, rfl⟩; exact ⟨m, a₁, a₂, (ihf hf _ _ _).1 h1, (ihg hg _ _ _).1 h2, rfl⟩
      · rintro ⟨m, a₁, a₂, h1, h2, rfl⟩; exact ⟨m, a₁, a₂, (ihf hf _ _ _).2 h1, (ihg hg _ _ _).2 h2, rfl⟩
  | tensor _ _ ihf ihg =>
      obtain ⟨hf, hg⟩ := (piecesLen_tensor Cat ws).1 hp
      intro bs bt a
      constructor
      · rintro ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩
        exact ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, (ihf hf _ _ _).1 h1, (ihg hg _ _ _).1 h2, rfl⟩
      · rintro ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩
        exact ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, (ihf hf _ _ _).2 h1, (ihg hg _ _ _).2 h2, rfl⟩
  | comp_assoc f g h =>
      intro bs bt a
      constructor
      · rintro ⟨m, a₁, a₂, ⟨m', a₃, a₄, h1, h2, rfl⟩, h3, rfl⟩
        exact ⟨m', a₃, a₄ || a₂, h1, ⟨m, a₄, a₂, h2, h3, rfl⟩, by simp [Bool.or_assoc]⟩
      · rintro ⟨m, a₁, a₂, h1, ⟨m', a₃, a₄, h2, h3, rfl⟩, rfl⟩
        exact ⟨m', a₁ || a₃, a₄, ⟨m, a₁, a₃, h1, h2, rfl⟩, h3, by simp [Bool.or_assoc]⟩
  | tensor_assoc f g h =>
      intro bs bt a
      constructor
      · rintro ⟨b₁₂, b₃, c₁₂, c₃, a₁₂, a₃, rfl, rfl, ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩, h3, rfl⟩
        exact ⟨b₁, b₂ ++ b₃, c₁, c₂ ++ c₃, a₁, a₂ || a₃, by simp, by simp, h1,
          ⟨b₂, b₃, c₂, c₃, a₂, a₃, rfl, rfl, h2, h3, rfl⟩, by simp [Bool.or_assoc]⟩
      · rintro ⟨b₁, b₂₃, c₁, c₂₃, a₁, a₂₃, rfl, rfl, h1, ⟨b₂, b₃, c₂, c₃, a₂, a₃, rfl, rfl, h2, h3, rfl⟩, rfl⟩
        exact ⟨b₁ ++ b₂, b₃, c₁ ++ c₂, c₃, a₁ || a₂, a₃, by simp, by simp,
          ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩, h3, by simp [Bool.or_assoc]⟩
  | id_comp f =>
      have hf : PiecesLen Cat ws f := ((piecesLen_comp Cat ws).1 hp).2
      intro bs bt a
      constructor
      · rintro ⟨m, a₁, a₂, ⟨rfl, -, rfl⟩, h2, rfl⟩
        have : ((m.any id || m.any id) || a₂) = a₂ := by
          cases hb : m.any id
          · simp
          · simp [termBits_act Cat ws f h2 (by simp [hb])]
        rw [this]; exact h2
      · intro h
        refine ⟨bs, bs.any id || bs.any id, a, ⟨rfl, (termBits_length Cat ws f hf h).1, rfl⟩, h, ?_⟩
        cases hb : bs.any id
        · simp
        · simp [termBits_act Cat ws f h (by simp [hb])]
  | comp_id f =>
      have hf : PiecesLen Cat ws f := ((piecesLen_comp Cat ws).1 hp).1
      intro bs bt a
      constructor
      · rintro ⟨m, a₁, a₂, h1, ⟨rfl, -, rfl⟩, rfl⟩
        have : (a₁ || (bt.any id || bt.any id)) = a₁ := by
          cases hb : bt.any id
          · simp
          · simp [termBits_act Cat ws f h1 (by simp [hb])]
        rw [this]; exact h1
      · intro h
        refine ⟨bt, a, bt.any id || bt.any id, h, ⟨rfl, (termBits_length Cat ws f hf h).2, rfl⟩, ?_⟩
        cases hb : bt.any id
        · simp
        · simp [termBits_act Cat ws f h (by simp [hb])]
  | unit_tensor f =>
      intro bs bt a
      constructor
      · rintro ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, ⟨rfl, h0, rfl⟩, h2, rfl⟩
        rw [List.length_eq_zero_iff.mp h0]; simpa using h2
      · intro h; exact ⟨[], bs, [], bt, false, a, rfl, rfl, ⟨rfl, rfl, rfl⟩, h, by simp⟩
  | tensor_unit f =>
      intro bs bt a
      constructor
      · rintro ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, ⟨rfl, h0, rfl⟩, rfl⟩
        rw [List.length_eq_zero_iff.mp h0]; simpa using h1
      · intro h; exact ⟨bs, [], bt, [], a, false, by simp, by simp, h, ⟨rfl, rfl, rfl⟩, by simp⟩
  | ident_append u v =>
      intro bs bt a
      constructor
      · rintro ⟨rfl, hl, rfl⟩
        simp only [List.length_append] at hl
        refine ⟨bt.take u.length, bt.drop u.length, bt.take u.length, bt.drop u.length, _, _,
          (List.take_append_drop _ _).symm, (List.take_append_drop _ _).symm, ⟨rfl, by simp; omega, rfl⟩,
          ⟨rfl, by simp; omega, rfl⟩, ?_⟩
        conv_lhs => rw [← List.take_append_drop u.length bt]
        simp only [List.any_append, Bool.or_self]
      · rintro ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, ⟨rfl, h1, rfl⟩, ⟨rfl, h2, rfl⟩, rfl⟩
        exact ⟨rfl, by simp [h1, h2], by simp only [List.any_append, Bool.or_self]⟩
  | interchange f g h k e1 e2 =>
      obtain ⟨hfg, hhk⟩ := (piecesLen_comp Cat ws).1 hp
      obtain ⟨hf, hg⟩ := (piecesLen_tensor Cat ws).1 hfg
      obtain ⟨hh, hk⟩ := (piecesLen_tensor Cat ws).1 hhk
      intro bs bt a
      constructor
      · rintro ⟨m, a₁, a₂, ⟨b₁, b₂, c₁, c₂, a₃, a₄, rfl, rfl, h1, h2, rfl⟩,
          ⟨d₁, d₂, e₁, e₂, a₅, a₆, hm, rfl, h3, h4, rfl⟩, rfl⟩
        have l1 := (termBits_length Cat ws f hf h1).2
        have l2 := (termBits_length Cat ws h hh h3).1
        obtain ⟨rfl, rfl⟩ := List.append_inj hm (by rw [l1, l2, e1])
        refine ⟨b₁, b₂, e₁, e₂, a₃ || a₅, a₄ || a₆, rfl, rfl, ⟨c₁, a₃, a₅, h1, h3, rfl⟩,
          ⟨c₂, a₄, a₆, h2, h4, rfl⟩, ?_⟩
        cases a₃ <;> cases a₄ <;> cases a₅ <;> cases a₆ <;> rfl
      · rintro ⟨b₁, b₂, e₁, e₂, a₁, a₂, rfl, rfl, ⟨c₁, a₃, a₅, h1, h3, rfl⟩, ⟨c₂, a₄, a₆, h2, h4, rfl⟩, rfl⟩
        refine ⟨c₁ ++ c₂, a₃ || a₄, a₅ || a₆, ⟨b₁, b₂, c₁, c₂, a₃, a₄, rfl, rfl, h1, h2, rfl⟩,
          ⟨c₁, c₂, e₁, e₂, a₅, a₆, rfl, rfl, h3, h4, rfl⟩, ?_⟩
        cases a₃ <;> cases a₄ <;> cases a₅ <;> cases a₆ <;> rfl


variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (oleg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
  (oenv : ℕ → Option (CExpr P.R.signature)) (i : ℕ)

/-! ## The nodes -/

/-- **A map applied to a node.** -/
theorem nodeBitsIncl_apply (m a : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a))
    (hm : NodeBitsIncl Cat ws (env m) (oenv m)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.apply m a))
      (Cat.nodePlus ws oleg K legs oenv i (.apply m a)) :=
  nodeBitsIncl_compParts Cat ws ha hm

/-- **A composite of two maps**: the disc of the first kept at a regrouping of its front by a juxtaposition of
identities, which passes the marking of the front; otherwise the construction (C1). -/
theorem nodeBitsIncl_mcomp (a b : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a))
    (hb : NodeBitsIncl Cat ws (env b) (oenv b))
    (hin : ∀ t, (env b).port = some t → InPort (plusKinds Cat ws) t)
    (hlen : ∀ Δ t xa, (env a).disc = some Δ → (env b).port = some t → oenv a = some xa →
      (runTgt (Cat.plusProgram ws) xa 0).length = (t.src (plusKinds Cat ws)).length) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.mcomp a b))
      (Cat.nodePlus ws oleg K legs oenv i (.mcomp a b)) := by
  show NodeBitsIncl Cat ws (regroupParts Cat ws (env a) (env b) ((legs b).map Prod.snd))
    ((oenv a).bind fun x => (oenv b).map fun y => .comp x y)
  unfold regroupParts
  split
  · rename_i Δ t T hΔ ht _
    split_ifs with h0
    · obtain ⟨xa, hxa, ia⟩ := ha.1 Δ hΔ
      obtain ⟨xb, hxb, ib⟩ := hb.2.2 t ht
      rw [hxa, hxb]
      refine nodeBitsIncl_discParts Cat ws fun bs bt act h => ?_
      obtain ⟨a₁, r₁, i₁⟩ := ia _ _ _ h
      have hl : bt.length = (t.src (plusKinds Cat ws)).length := by
        rw [(bitRel_length xa r₁ 0).2, hlen Δ t xa hΔ ht hxa]
      obtain ⟨a₂, r₂, i₂⟩ := ib _ _ _ (termBits_inPort_zero Cat ws (hin t ht) h0.1 bt hl)
      exact ⟨a₁ || a₂, ⟨bt, a₁, a₂, r₁, r₂, rfl⟩, fun h => by simp [i₁ h]⟩
    · exact nodeBitsIncl_compParts Cat ws ha hb
  · exact nodeBitsIncl_compParts Cat ws ha hb

/-! ## Letters of the ports -/

/-- **The ports of the expansion read listed letters** when the words of the program of the expansion are listed. -/
theorem listed_pws (hL : Cat.WordsListed ws) (ps : List (ℕ × Bool)) : Cat.Listed (Cat.pws ws ps) := by
  intro a ha
  simp only [PlusCatalogue.pws, List.mem_flatMap] at ha
  obtain ⟨p, -, hp⟩ := ha
  unfold portWordAt at hp
  split_ifs at hp
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hp
    obtain ⟨⟨b, f⟩, hb, rfl⟩ := hp
    simpa using Cat.letters_dual _ (hL _ _ hb)
  · exact hL _ _ hp

theorem length_flatMap_leafPorts {X : Word} (hX : Cat.Listed X) :
    ((leafPorts Cat ws X).flatMap (portWordAt (Cat.plusProgram ws))).length = X.length := by
  have := pws_leafPorts (Cat := Cat) (ws := ws) X hX
  unfold PlusCatalogue.pws at this
  rw [this]

theorem length_itemPorts_dual (it : Item) :
    (((Cat.itemPorts ws it.dual)).flatMap (portWordAt (Cat.plusProgram ws))).length =
      ((Cat.itemPorts ws it).flatMap (portWordAt (Cat.plusProgram ws))).length := by
  cases it with
  | node i b =>
      simp only [Item.dual, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases b <;> simp [portWordAt, WordNode.dualWord]
  | wire a =>
      have one : ∀ l : Letter, l ∈ Cat.letters →
          (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws l, false)).length = 1 := fun l hl => by
        simp [portWordAt, Cat.word_leafAddr ws l hl]
      have cnt : ∀ w : Word, (∀ l ∈ w, l ∈ Cat.letters) →
          ((w.map fun l => (Cat.leafAddr ws l, false)).flatMap (portWordAt (Cat.plusProgram ws))).length = w.length := by
        intro w hw
        induction w with
        | nil => rfl
        | cons l w ih =>
            simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
            rw [one l (hw l (by simp)), ih fun x hx => hw x (by simp [hx])]
            omega
      simp only [Item.dual, PlusCatalogue.itemPorts]
      rw [cnt _ (Cat.wl_listed _), cnt _ (Cat.wl_listed _), Cat.wl_dual]
      simp [WordNode.dualWord]

/-- **The dual of a list of items has as many letters.** -/
theorem length_discLetters_dualItems : ∀ l : List Item,
    (discLetters Cat ws (dualItems l)).length = (discLetters Cat ws l).length
  | [] => rfl
  | it :: l => by
      have ih := length_discLetters_dualItems l
      have h1 := length_itemPorts_dual Cat ws it
      simp only [discLetters, PlusCatalogue.pws, PlusCatalogue.ports, dualItems, List.reverse_cons,
        List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append] at ih h1 ⊢
      omega

/-! ## A bending -/

/-- **A bending of the first source letters of a map into the front**: the cup of their duals beside the identity of
the rest of the port, then the dual letters as a leg before the disc of the map. -/
theorem nodeBitsIncl_bend (hL : Cat.WordsListed ws) (a n : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.bend a n))
      (Cat.nodePlus ws oleg K legs oenv i (.bend a n)) := by
  simp only [nodeParts]
  split
  · rename_i da c hda hc
    obtain ⟨x, hxo, ix⟩ := ha.1 da hda
    have hold : Cat.nodePlus ws oleg K legs oenv i (.bend a n) =
        some (.comp (.tensor (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1))) (Cat.idPorts ws (Cat.ports ws c.2)))
          (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws c.1))) x)) := by
      obtain ⟨la, hla, hs⟩ := Option.bind_eq_some_iff.mp hc
      simp only [PlusCatalogue.nodePlus, hxo, Option.bind_some, hla, hs, Option.map_some]
    rw [hold]
    refine nodeBitsIncl_discParts Cat ws fun bs bt act h => ?_
    have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
    have hX : (discLetters Cat ws (dualItems c.1)).length =
        ((dualPorts (Cat.ports ws c.1)).flatMap (portWordAt (Cat.plusProgram ws))).length := by
      rw [length_flatMap_dualPorts, length_discLetters_dualItems]; rfl
    obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := h
    obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, rfl, rfl, hcup, hz, rfl⟩ := h1
    obtain ⟨rfl, hzl, rfl⟩ := hz
    obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, hm, rfl, hx, hr, rfl⟩ := h2
    obtain ⟨rfl, hxl, rfl⟩ := hx
    rw [termBits_atom_of (by simp [plusKinds])] at hcup
    obtain ⟨rfl, u, hu, rfl, rfl⟩ := bitRel_cupPorts Cat ws hemp _ _ _ _ hcup
    rw [length_flatMap_leafPorts Cat ws (X := discLetters Cat ws (dualItems c.1)) (listed_pws Cat ws hL _)] at hu
    have hd : e₁ = u ∧ d₂ = u.reverse ++ c₂ :=
      List.append_inj (by rw [← hm]; simp) (by rw [hxl, hu])
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨a₇, r₇, i₇⟩ := bitsIncl_tensor_nil Cat ws ix _ _ _ hr
    refine ⟨_, ⟨e₁ ++ e₁.reverse ++ c₂, _, _,
      ⟨[], c₂, e₁ ++ e₁.reverse, c₂, _, _, rfl, rfl,
        bitRel_cupPorts_of Cat ws hemp _ e₁ (by rw [hu, hX]),
        bitRel_idPorts_of Cat ws hemp _ c₂ (by rw [hzl]; rfl), rfl⟩,
      ⟨e₁, e₁.reverse ++ c₂, e₁, e₂, _, _, by simp, rfl,
        bitRel_idPorts_of Cat ws hemp _ e₁ (by rw [hu, hX]), r₇, rfl⟩, rfl⟩, fun hh => ?_⟩
    cases h₁ : e₁.any id <;> cases h₂ : c₂.any id <;> cases a₆ <;> simp_all
  · exact nodeBitsIncl_none Cat ws _

/-! ## A cup placed in the front of a disc -/

theorem listed_flatW (w : Word) : Cat.Listed (Cat.flatW w) := by
  intro a ha
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨b, -, hb⟩ := ha
  exact Cat.wl_listed b a hb

/-- **The marking of the cup of a listed string**: a list of its length and its reverse. -/
theorem termBits_cup {X : Word} (hX : Cat.Listed X) {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (.atom ((plusKinds Cat ws).cup X)) bs bt a) :
    bs = [] ∧ ∃ u : List Bool, u.length = X.length ∧ bt = u ++ u.reverse ∧ a = u.any id := by
  rw [termBits_atom_of (by simp [plusKinds])] at h
  obtain ⟨rfl, u, hu, rfl, rfl⟩ := bitRel_cupPorts Cat ws (portWordAt_emptyAddr (Cat := Cat) (ws := ws)) _ _ _ _ h
  exact ⟨rfl, u, by rw [hu, length_flatMap_leafPorts Cat ws hX], rfl, rfl⟩

theorem piecesLen_cup {X : Word} (hX : Cat.Listed X) : PiecesLen Cat ws (.atom ((plusKinds Cat ws).cup X)) := by
  intro a ha _
  simp only [Term.parts, List.mem_singleton] at ha
  subst ha
  have h := bitRel_cupPorts_of Cat ws (portWordAt_emptyAddr (Cat := Cat) (ws := ws)) (leafPorts Cat ws X)
    (List.replicate X.length false) (by rw [List.length_replicate, length_flatMap_leafPorts Cat ws hX])
  have := bitRel_length _ h 0
  simp only [List.length_nil, List.length_append, List.length_reverse, List.length_replicate] at this
  simp only [plusKinds, List.length_nil, List.length_append]
  refine ⟨this.1.symm, ?_⟩
  rw [← this.2, WordNode.dualWord, List.length_map, List.length_reverse]

theorem piecesLen_frontCup (n : ℕ) (F : Word) {X : Word} (hX : Cat.Listed X) :
    PiecesLen Cat ws (frontCup (plusKinds Cat ws) n F X) := by
  simp only [frontCup, piecesLen_tensor]
  exact ⟨fun a ha => by simp [Term.parts] at ha, piecesLen_cup Cat ws hX, fun a ha => by simp [Term.parts] at ha⟩

/-- **The marking of a disc with a cup placed in its front**: a marking of the disc, with the bits of the cup, a list
and its reverse, inserted at the place of the cup. -/
theorem termBits_insertCup {Δ : Disc Letter (Piece P)} {n : ℕ} {X : Word} (hv : Δ.Valid (plusKinds Cat ws))
    (hp : Δ.Placeable (plusKinds Cat ws) n) (hn : n ≤ (Disc.front (plusKinds Cat ws) Δ).length)
    (hpl : PiecesLen Cat ws (Disc.term (plusKinds Cat ws) Δ)) (hX : Cat.Listed X) {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (Δ.insertCup (plusKinds Cat ws) n X)) bs bt a) :
    ∃ bm a₀ u, termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) bs bm a₀ ∧ u.length = X.length ∧
      bt = bm.take n ++ (u ++ u.reverse) ++ bm.drop n ∧ (a = true → (a₀ || u.any id) = true) ∧
      bm.length = (Disc.front (plusKinds Cat ws) Δ).length := by
  have e := Disc.term_insertCup Δ n X hv hp
  have hpl' : PiecesLen Cat ws (.comp (Disc.term (plusKinds Cat ws) Δ)
      (frontCup (plusKinds Cat ws) n (Disc.front (plusKinds Cat ws) Δ) X)) :=
    (piecesLen_comp Cat ws).2 ⟨hpl, piecesLen_frontCup Cat ws n _ hX⟩
  rw [termBits_equiv Cat ws e ((Term.Equiv.piecesLen Cat ws e).2 hpl')] at h
  obtain ⟨bm, a₀, a₁, h0, hf, rfl⟩ := h
  have hlen : bm.length = (Disc.front (plusKinds Cat ws) Δ).length := by
    rw [(termBits_length Cat ws _ hpl h0).2, (Disc.term_typed _ Δ hv).2.2]
  obtain ⟨b₁, b₂₃, c₁, c₂₃, x₁, x₂₃, rfl, rfl, ⟨rfl, hl1, rfl⟩, h23, rfl⟩ := hf
  obtain ⟨b₂, b₃, c₂, c₃, x₂, x₃, rfl, rfl, hcup, ⟨rfl, hl3, rfl⟩, rfl⟩ := h23
  obtain ⟨rfl, u, hu, rfl, rfl⟩ := termBits_cup Cat ws hX hcup
  have hb1 : c₁.length = n := by rw [hl1, List.length_take]; omega
  refine ⟨c₁ ++ ([] ++ c₃), a₀, u, h0, hu, ?_, fun ha => ?_, hlen⟩
  · simp only [List.nil_append]
    rw [List.take_left' hb1, List.drop_left' hb1]; simp
  · have hact := termBits_act Cat ws _ h0
    cases ha0 : a₀ <;> cases hu' : u.any id <;> cases hc1 : c₁.any id <;> cases hc3 : c₃.any id <;>
      simp_all

theorem take_drop_mid (A u v B : List Bool) {n : ℕ} (hA : A.length = n) :
    (A ++ (u ++ v) ++ B).take (n + u.length) = A ++ u ∧ (A ++ (u ++ v) ++ B).drop (n + u.length) = v ++ B := by
  have e : A ++ (u ++ v) ++ B = (A ++ u) ++ (v ++ B) := by simp
  rw [e]
  have hl : (A ++ u).length = n + u.length := by simp [hA]
  exact ⟨List.take_left' hl, List.drop_left' hl⟩

/-- **The marking of a disc with the nested cups of blocks placed in its front**: a marking of the disc with the bits
of the blocks, a list and its reverse, inserted at the place of the cups. -/
theorem termBits_insertCups : ∀ (Xs : List Word) (Δ : Disc Letter (Piece P)) (n : ℕ),
    (∀ X ∈ Xs, ∀ w ∈ X, ¬ (plusKinds Cat ws).colour w) → (∀ X ∈ Xs, Cat.Listed X) →
    Δ.Valid (plusKinds Cat ws) → Δ.Placeable (plusKinds Cat ws) n → n ≤ (Disc.front (plusKinds Cat ws) Δ).length →
    PiecesLen Cat ws (Disc.term (plusKinds Cat ws) Δ) → ∀ {bs bt : List Bool} {a : Bool},
    termBits Cat ws (Disc.term (plusKinds Cat ws) (Δ.insertCups (plusKinds Cat ws) n Xs)) bs bt a →
    ∃ bm a₀ U, termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) bs bm a₀ ∧ U.length = Xs.flatten.length ∧
      bt = bm.take n ++ (U ++ U.reverse) ++ bm.drop n ∧ (a = true → (a₀ || U.any id) = true) ∧
      bm.length = (Disc.front (plusKinds Cat ws) Δ).length
  | [], Δ, n, _, _, hv, hp, hn, hpl, bs, bt, a, h => by
      refine ⟨bt, a, [], h, rfl, by simp, fun ha => by simp [ha], ?_⟩
      rw [(termBits_length Cat ws _ hpl h).2, (Disc.term_typed _ Δ hv).2.2]
  | X :: Xs, Δ, n, hXc, hXl, hv, hp, hn, hpl, bs, bt, a, h => by
      simp only [Disc.insertCups] at h
      have hX1 : ∀ w ∈ X, ¬ (plusKinds Cat ws).colour w := hXc X List.mem_cons_self
      have hv' := Disc.valid_insertCup Δ n X hX1 hv hp
      obtain ⟨hp', hn'⟩ := Disc.placeable_mid Δ n X hv hn hp
      have e := Disc.term_insertCup Δ n X hv hp
      have hpl' : PiecesLen Cat ws (Disc.term (plusKinds Cat ws) (Δ.insertCup (plusKinds Cat ws) n X)) :=
        (Term.Equiv.piecesLen Cat ws e).2
          ((piecesLen_comp Cat ws).2 ⟨hpl, piecesLen_frontCup Cat ws n _ (hXl X List.mem_cons_self)⟩)
      obtain ⟨bm', a₀', U₂, h1, hU₂, rfl, ia, hl'⟩ := termBits_insertCups Xs _ (n + X.length)
        (fun Y hY => hXc Y (List.mem_cons_of_mem _ hY)) (fun Y hY => hXl Y (List.mem_cons_of_mem _ hY))
        hv' hp' hn' hpl' h
      obtain ⟨bm, a₀, u, h0, hu, rfl, ia', hl⟩ := termBits_insertCup Cat ws hv hp hn hpl
        (hXl X List.mem_cons_self) h1
      have hA : (bm.take n).length = n := by rw [List.length_take]; omega
      obtain ⟨t1, t2⟩ := take_drop_mid (bm.take n) u u.reverse (bm.drop n) hA
      rw [← hu]
      refine ⟨bm, a₀, u ++ U₂, h0, by simp [hu, hU₂], ?_, fun ha => ?_, hl⟩
      · rw [t1, t2]; simp
      · have := ia ha
        simp only [Bool.or_eq_true_iff, List.any_append] at this ⊢
        rcases this with h' | h'
        · rcases Bool.or_eq_true_iff.mp (ia' h') with h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
        · exact Or.inr (Or.inr h')



/-! ## A cup placed at given items -/

/-- **The cup of a node placed after the items `c.1`**, beside the identities of the items: it inserts the bits of the
cup, a list and its reverse, after the letters of `c.1`. -/
theorem bitRel_placeTail {p : ℕ} (hp : p < ws.length) (c : List Item × List Item) (bm U : List Bool)
    (hbm : bm.length = (discLetters Cat ws c.1).length + (discLetters Cat ws c.2).length)
    (hU : U.length = (Cat.flatW (ws.word p)).length) :
    ∃ a', BitRel (Cat.plusProgram ws) (.tensor (Cat.idPorts ws (Cat.ports ws c.1))
        (.tensor (.cup (Cat.flatAddr ws p, false)) (Cat.idPorts ws (Cat.ports ws c.2))))
      bm (bm.take (discLetters Cat ws c.1).length ++ (U ++ U.reverse) ++ bm.drop (discLetters Cat ws c.1).length) a' ∧
      ((bm.any id || U.any id) = true → a' = true) := by
  have hemp := portWordAt_emptyAddr (Cat := Cat) (ws := ws)
  have hcupR : BitRel (Cat.plusProgram ws) (CExpr.cup (S := P.R.signature) (Cat.flatAddr ws p, false)) [] (U ++ U.reverse)
      (([] : List Bool).any id || (U ++ U.reverse).any id) := by
    refine ⟨rfl, ⟨U, ?_, rfl⟩, rfl⟩
    simp only [portWordAt, Bool.false_eq_true, ite_false]
    rw [Cat.word_flatAddr ws p hp, hU]; rfl
  refine ⟨_, ⟨bm.take (discLetters Cat ws c.1).length, bm.drop (discLetters Cat ws c.1).length,
    bm.take (discLetters Cat ws c.1).length, (U ++ U.reverse) ++ bm.drop (discLetters Cat ws c.1).length, _, _,
    (List.take_append_drop _ _).symm, by simp,
    bitRel_idPorts_of Cat ws hemp _ _ (by rw [List.length_take]; simp only [discLetters, PlusCatalogue.pws] at hbm ⊢; omega),
    ⟨[], bm.drop (discLetters Cat ws c.1).length, U ++ U.reverse, bm.drop (discLetters Cat ws c.1).length, _, _,
      rfl, rfl, hcupR,
      bitRel_idPorts_of Cat ws hemp _ _ (by rw [List.length_drop]; simp only [discLetters, PlusCatalogue.pws] at hbm ⊢; omega),
      rfl⟩, rfl⟩, fun h => ?_⟩
  conv at h => lhs; rw [← List.take_append_drop (discLetters Cat ws c.1).length bm]
  simp only [List.any_append, List.any_reverse, Bool.or_eq_true_iff, List.any_nil, Bool.false_or, Bool.or_self] at h ⊢
  tauto

/-- **A cup placed at given items of a node**: the nested cups of the blocks of its string pushed into the disc of the
node, the identity with the cup beside it in its port. -/
theorem nodeBitsIncl_placeCup (p a n : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a))
    (hok : ∀ la, legs a = some la → PartsOK Cat ws (env a) la.1 la.2)
    (hpl : ∀ Δ, (env a).disc = some Δ → PiecesLen Cat ws (Disc.term (plusKinds Cat ws) Δ))
    (hp : p < ws.length) (hXc : ∀ w ∈ Cat.flatW (ws.word p), ¬ (plusKinds Cat ws).colour w)
    (hXs : (cupBlocks Cat ws p G).flatten = Cat.flatW (ws.word p)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.placeCup p a n))
      (Cat.nodePlus ws oleg K legs oenv i (.placeCup p a n)) := by
  simp only [nodeParts]
  split
  · rename_i c hc
    obtain ⟨la, hla, hs⟩ := Option.bind_eq_some_iff.mp hc
    have hT := (splitItems_spec ws n la.2 c hs).1
    have ok := hok la hla
    have hold : ∀ x, oenv a = some x → Cat.nodePlus ws oleg K legs oenv i (.placeCup p a n) =
        some (.comp x (.tensor (Cat.idPorts ws (Cat.ports ws c.1))
          (.tensor (.cup (Cat.flatAddr ws p, false)) (Cat.idPorts ws (Cat.ports ws c.2))))) := by
      intro x hx
      simp only [PlusCatalogue.nodePlus, hx, Option.bind_some, hla, hs, Option.map_some]
    have hD : ∀ da, (env a).disc = some da → ∃ x, Cat.nodePlus ws oleg K legs oenv i (.placeCup p a n) = some x ∧
        BitsIncl Cat ws (Disc.term (plusKinds Cat ws)
          (da.insertCups (plusKinds Cat ws) (discLetters Cat ws c.1).length (cupBlocks Cat ws p G))) x := by
      intro da hda
      obtain ⟨x, hxo, ix⟩ := ha.1 da hda
      refine ⟨_, hold x hxo, fun bs bt act h => ?_⟩
      obtain ⟨v1, -, f1, pl1⟩ := ok.1 da hda
      have hfr : Disc.front (plusKinds Cat ws) da = discLetters Cat ws c.1 ++ discLetters Cat ws c.2 := by
        rw [f1, hT, discLetters_append]
      obtain ⟨bm, a₀, U, h0, hU, rfl, ia, hl⟩ := termBits_insertCups Cat ws (cupBlocks Cat ws p G) da _
        (fun X hX w hw => hXc w (by rw [← hXs]; exact List.mem_flatten.mpr ⟨X, hX, hw⟩))
        (fun X hX w hw => listed_flatW Cat (ws.word p) w (by rw [← hXs]; exact List.mem_flatten.mpr ⟨X, hX, hw⟩))
        v1 (pl1 c.1 c.2 hT) (by rw [hfr, List.length_append]; omega) (hpl da hda) h
      obtain ⟨a₀', r₀, i₀⟩ := ix _ _ _ h0
      obtain ⟨a', rt, it⟩ := bitRel_placeTail Cat ws hp c bm U (by rw [hl, hfr, List.length_append])
        (by rw [hU, hXs])
      refine ⟨a₀' || a', ⟨bm, a₀', a', r₀, rt, rfl⟩, fun hh => ?_⟩
      rcases Bool.or_eq_true_iff.mp (ia hh) with h' | h'
      · simp [i₀ h']
      · simp [it (by simp [h'])]
    refine ⟨?_, ?_, ?_⟩
    · intro Δ hΔ
      obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hΔ
      exact hD da hda
    · intro b hb
      obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨x, hx, ix⟩ := hD da hda
      exact ⟨x, hx, bitsIncl_tensor_nil Cat ws ix⟩
    · intro q hq
      obtain ⟨t, ht, hq⟩ := Option.bind_eq_some_iff.mp hq
      cases t with
      | ident w =>
          simp only [portCup, Option.some.injEq] at hq
          subst hq
          obtain ⟨x, hxo, ix⟩ := ha.2.2 _ ht
          obtain ⟨-, -, -, htg⟩ := ok.2.2 _ ht
          simp only [Term.tgt] at htg
          have hw : w.length = (discLetters Cat ws c.1).length + (discLetters Cat ws c.2).length := by
            rw [htg, hT, discLetters_append, List.length_append]
          refine ⟨_, hold x hxo, fun bs bt act h => ?_⟩
          obtain ⟨b₁, b₂₃, c₁, c₂₃, x₁, x₂₃, rfl, rfl, ⟨rfl, hl1, rfl⟩, h23, rfl⟩ := h
          obtain ⟨b₂, b₃, c₂, c₃, x₂, x₃, rfl, rfl, hcup, ⟨rfl, hl3, rfl⟩, rfl⟩ := h23
          obtain ⟨rfl, u, hu, rfl, rfl⟩ := termBits_cup Cat ws (listed_flatW Cat _) hcup
          have hb1 : c₁.length = (discLetters Cat ws c.1).length := by rw [hl1, List.length_take]; omega
          have hbs : (c₁ ++ ([] ++ c₃)).length = w.length := by
            simp only [List.nil_append, List.length_append, hl1, hl3, List.length_take, List.length_drop]; omega
          obtain ⟨a₀', r₀, i₀⟩ := ix _ _ _ (show termBits Cat ws (.ident w) (c₁ ++ ([] ++ c₃)) (c₁ ++ ([] ++ c₃)) _ from
            ⟨rfl, hbs, rfl⟩)
          obtain ⟨a', rt, it⟩ := bitRel_placeTail Cat ws hp c (c₁ ++ ([] ++ c₃)) u (by rw [hbs, hw]) hu
          have e1 : (c₁ ++ ([] ++ c₃)).take (discLetters Cat ws c.1).length = c₁ := by
            rw [List.nil_append, List.take_left' hb1]
          have e2 : (c₁ ++ ([] ++ c₃)).drop (discLetters Cat ws c.1).length = c₃ := by
            rw [List.nil_append, List.drop_left' hb1]
          rw [e1, e2] at rt
          refine ⟨a₀' || a', ⟨_, a₀', a', r₀, by simpa using rt, rfl⟩, fun hh => ?_⟩
          simp only [List.any_append, List.nil_append, Bool.or_eq_true_iff, Bool.or_self] at hh i₀ it ⊢
          rcases hh with hh | hh | hh
          · exact Or.inl (i₀ (Or.inl hh))
          · exact Or.inr (it (Or.inr hh))
          · exact Or.inl (i₀ (Or.inr hh))
      | _ => simp [portCup] at hq
  · exact nodeBitsIncl_none Cat ws _

end SymPlGH.Paper.Section14Composite
