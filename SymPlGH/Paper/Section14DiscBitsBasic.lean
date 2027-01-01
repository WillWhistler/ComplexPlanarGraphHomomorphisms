module

public import SymPlGH.Paper.Section14CompositeNodes
public import SymPlGH.Paper.Section14DiscBits
public import SymPlGH.Paper.Section14RecordPlusWords
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# Marked wires through the basic blocks (Section 14.10, Lemma 14.55)

DRAFT relation `BitRel` (to be replaced by the shared old-side relation).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record


variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The marked wires through a part of `D⁺′`**: a local tensor is one block, unmarked at its boundary and
inactive; any other part as its expression; an identity passes its bits. -/
def termBits : Term Letter (Piece P) → List Bool → List Bool → Bool → Prop
  | .atom a, bs, bt, act => if a.kind = .local then
        bs = List.replicate a.src.length false ∧ bt = List.replicate a.tgt.length false ∧ act = false
      else BitRel (Cat.plusProgram ws) a.expr bs bt act
  | .ident w, bs, bt, act => bt = bs ∧ bs.length = w.length ∧ act = (bs.any id || bt.any id)
  | .comp f g, bs, bt, act => ∃ m a₁ a₂, termBits f bs m a₁ ∧ termBits g m bt a₂ ∧ act = (a₁ || a₂)
  | .tensor f g, bs, bt, act => ∃ b₁ b₂ c₁ c₂ a₁ a₂, bs = b₁ ++ b₂ ∧ bt = c₁ ++ c₂ ∧ termBits f b₁ c₁ a₁ ∧
      termBits g b₂ c₂ a₂ ∧ act = (a₁ || a₂)

/-- **A part of `D⁺′` whose marked wires are those of an old expression**, activity kept. -/
def BitsIncl (t : Term Letter (Piece P)) (x : CExpr P.R.signature) : Prop :=
  ∀ bs bt act, termBits Cat ws t bs bt act →
    ∃ act', BitRel (Cat.plusProgram ws) x bs bt act' ∧ (act = true → act' = true)

/-! ## Identities of lists of ports -/

section Ports

variable {W : WordProgram}

theorem portWordAt_flip_length (W : WordProgram) (p : ℕ × Bool) :
    (portWordAt W (p.1, !p.2)).length = (portWordAt W p).length := by
  cases p with | mk q b => cases b <;> simp [portWordAt, WordNode.dualWord]

theorem length_flatMap_dualPorts (W : WordProgram) (ps : List (ℕ × Bool)) :
    ((dualPorts ps).flatMap (portWordAt W)).length = (ps.flatMap (portWordAt W)).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [dualPorts, List.reverse_cons, List.map_append, List.flatMap_append, List.length_append,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
      rw [ih, portWordAt_flip_length]; omega

section Eqns

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem bitRel_comp_iff {f g : CExpr S} {bs bt : List Bool} {a : Bool} :
    BitRel W (.comp f g) bs bt a ↔ ∃ m a₁ a₂, BitRel W f bs m a₁ ∧ BitRel W g m bt a₂ ∧ a = (a₁ || a₂) :=
  Iff.rfl

theorem bitRel_tensor_iff {f g : CExpr S} {bs bt : List Bool} {a : Bool} :
    BitRel W (.tensor f g) bs bt a ↔ ∃ b₁ b₂ c₁ c₂ a₁ a₂, bs = b₁ ++ b₂ ∧ bt = c₁ ++ c₂ ∧ BitRel W f b₁ c₁ a₁ ∧
      BitRel W g b₂ c₂ a₂ ∧ a = (a₁ || a₂) := Iff.rfl

theorem bitRel_identity_iff {p : ℕ × Bool} {bs bt : List Bool} {a : Bool} :
    BitRel (S := S) W (.identity p) bs bt a ↔
      bt = bs ∧ bs.length = (portWordAt W p).length ∧ a = (bs.any id || bt.any id) := Iff.rfl

theorem bitRel_cup_iff {p : ℕ × Bool} {bs bt : List Bool} {a : Bool} :
    BitRel (S := S) W (.cup p) bs bt a ↔ bs = [] ∧
      (∃ u : List Bool, u.length = (portWordAt W p).length ∧ bt = u ++ u.reverse) ∧ a = (bs.any id || bt.any id) :=
  Iff.rfl

theorem bitRel_cap_iff {p : ℕ × Bool} {bs bt : List Bool} {a : Bool} :
    BitRel (S := S) W (.cap p) bs bt a ↔ bt = [] ∧
      (∃ u : List Bool, u.length = (portWordAt W p).length ∧ bs = u.reverse ++ u) ∧ a = (bs.any id || bt.any id) :=
  Iff.rfl

theorem bitRel_identity_self {p : ℕ × Bool} {b : List Bool} (h : b.length = (portWordAt W p).length) :
    BitRel (S := S) W (.identity p) b b (b.any id) := by
  rw [bitRel_identity_iff]; exact ⟨rfl, h, by simp⟩

end Eqns

/-- **The cups of a list of ports**: their bits are a list and its reverse. -/
theorem bitRel_cupPorts (hemp : portWordAt W (Cat.emptyAddr ws, false) = []) :
    ∀ (ps : List (ℕ × Bool)) (bs bt : List Bool) (a : Bool), BitRel W (Cat.cupPorts ws ps) bs bt a →
      bs = [] ∧ ∃ u : List Bool, u.length = (ps.flatMap (portWordAt W)).length ∧ bt = u ++ u.reverse ∧ a = u.any id
  | [], bs, bt, a, h => by
      have := bitRel_idPorts Cat ws hemp [] bs bt a h
      obtain ⟨rfl, h1, rfl⟩ := this
      rw [List.length_eq_zero_iff.mp h1]
      exact ⟨rfl, [], rfl, rfl, rfl⟩
  | [p], bs, bt, a, h => by
      rw [show Cat.cupPorts ws [p] = .cup p from rfl, bitRel_cup_iff] at h
      obtain ⟨rfl, ⟨u, hu, rfl⟩, rfl⟩ := h
      exact ⟨rfl, u, by simpa using hu, rfl, by simp⟩
  | p :: q :: ps, bs, bt, a, h => by
      rw [show Cat.cupPorts ws (p :: q :: ps) = .comp (.cup p) (.tensor (.identity p)
        (.tensor (Cat.cupPorts ws (q :: ps)) (.identity (p.1, !p.2)))) from rfl, bitRel_comp_iff] at h
      obtain ⟨m, a₁, a₂, h0, h1, ha⟩ := h
      rw [bitRel_cup_iff] at h0
      obtain ⟨hbs, ⟨w, hw, hm⟩, ha1⟩ := h0
      rw [bitRel_tensor_iff] at h1
      obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, hm2, hbt, hi1, h2, ha2⟩ := h1
      rw [bitRel_identity_iff] at hi1
      obtain ⟨hc1, hb1, ha3⟩ := hi1
      rw [bitRel_tensor_iff] at h2
      obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, hb2, hc2, h3, hi2, ha4⟩ := h2
      rw [bitRel_identity_iff] at hi2
      obtain ⟨he2, hd2, ha6⟩ := hi2
      obtain ⟨hd1, v, hv, he1, ha5⟩ := bitRel_cupPorts hemp (q :: ps) d₁ e₁ a₅ h3
      subst hbs hm hb2 hc2 hd1 he1 hbt ha ha1 ha2 ha3 ha4 ha5 ha6
      subst c₁ e₂
      simp only [List.nil_append] at hm2
      have e1 : b₁ = w := (List.append_inj_left hm2 (by omega)).symm
      subst e1
      have e2 : d₂ = b₁.reverse := (List.append_inj_right hm2 rfl).symm
      subst e2
      refine ⟨rfl, b₁ ++ v, ?_, by simp, ?_⟩
      · simp only [List.length_append, List.flatMap_cons] at hv hb1 ⊢; omega
      · simp only [List.any_append, List.any_reverse, List.any_nil, Bool.false_or]
        generalize b₁.any id = x; generalize v.any id = y
        cases x <;> cases y <;> rfl

theorem bitRel_cupPorts_of (hemp : portWordAt W (Cat.emptyAddr ws, false) = []) :
    ∀ (ps : List (ℕ × Bool)) (u : List Bool), u.length = (ps.flatMap (portWordAt W)).length →
      BitRel W (Cat.cupPorts ws ps) [] (u ++ u.reverse) (u.any id)
  | [], u, hu => by
      rw [List.length_eq_zero_iff.mp (show u.length = 0 by simpa using hu)]
      exact bitRel_idPorts_of Cat ws hemp [] [] rfl
  | [p], u, hu => by
      rw [show Cat.cupPorts ws [p] = .cup p from rfl, bitRel_cup_iff]
      exact ⟨rfl, ⟨u, by simpa using hu, rfl⟩, by simp⟩
  | p :: q :: ps, u, hu => by
      have hu' : u.length = (portWordAt W p).length + ((q :: ps).flatMap (portWordAt W)).length := by
        simpa using hu
      obtain ⟨w, v, rfl, hw⟩ : ∃ w v, u = w ++ v ∧ w.length = (portWordAt W p).length :=
        ⟨u.take (portWordAt W p).length, u.drop (portWordAt W p).length, (List.take_append_drop _ _).symm,
          by simp; omega⟩
      have hv : v.length = ((q :: ps).flatMap (portWordAt W)).length := by
        simp only [List.length_append] at hu'; omega
      rw [show Cat.cupPorts ws (p :: q :: ps) = .comp (.cup p) (.tensor (.identity p)
        (.tensor (Cat.cupPorts ws (q :: ps)) (.identity (p.1, !p.2)))) from rfl, bitRel_comp_iff]
      refine ⟨w ++ w.reverse, ([].any id || (w ++ w.reverse).any id), (w.any id || (v.any id || w.reverse.any id)),
        ?_, ?_, ?_⟩
      · rw [bitRel_cup_iff]; exact ⟨rfl, ⟨w, hw, rfl⟩, rfl⟩
      · rw [bitRel_tensor_iff]
        refine ⟨w, w.reverse, w, (v ++ v.reverse) ++ w.reverse, w.any id, (v.any id || w.reverse.any id), rfl,
          by simp, bitRel_identity_self hw, ?_, rfl⟩
        rw [bitRel_tensor_iff]
        refine ⟨[], w.reverse, v ++ v.reverse, w.reverse, v.any id, w.reverse.any id, rfl, rfl,
          bitRel_cupPorts_of hemp (q :: ps) v hv, bitRel_identity_self (by simp [portWordAt_flip_length, hw]),
          rfl⟩
      · simp only [List.any_append, List.any_reverse, List.any_nil, Bool.false_or]
        generalize w.any id = x; generalize v.any id = y
        cases x <;> cases y <;> rfl

/-- **The caps of a list of ports**: their bits are the reverse of a list and the list. -/
theorem bitRel_capPorts (hemp : portWordAt W (Cat.emptyAddr ws, false) = []) :
    ∀ (ps : List (ℕ × Bool)) (bs bt : List Bool) (a : Bool), BitRel W (Cat.capPorts ws ps) bs bt a →
      bt = [] ∧ ∃ u : List Bool, u.length = (ps.flatMap (portWordAt W)).length ∧ bs = u.reverse ++ u ∧ a = u.any id
  | [], bs, bt, a, h => by
      have := bitRel_idPorts Cat ws hemp [] bs bt a h
      obtain ⟨rfl, h1, rfl⟩ := this
      rw [List.length_eq_zero_iff.mp h1]
      exact ⟨rfl, [], rfl, rfl, rfl⟩
  | [p], bs, bt, a, h => by
      rw [show Cat.capPorts ws [p] = .cap p from rfl, bitRel_cap_iff] at h
      obtain ⟨rfl, ⟨u, hu, rfl⟩, rfl⟩ := h
      exact ⟨rfl, u, by simpa using hu, rfl, by simp⟩
  | p :: q :: ps, bs, bt, a, h => by
      rw [show Cat.capPorts ws (p :: q :: ps) = .comp (.tensor (Cat.idPorts ws (dualPorts (q :: ps)))
        (.tensor (.cap p) (Cat.idPorts ws (q :: ps)))) (Cat.capPorts ws (q :: ps)) from rfl, bitRel_comp_iff] at h
      obtain ⟨m, a₁, a₂, h1, h4, ha⟩ := h
      rw [bitRel_tensor_iff] at h1
      obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, hbs, hm, hi1, h2, ha1⟩ := h1
      rw [bitRel_tensor_iff] at h2
      obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, hb2, hc2, hcap, hi3, ha4⟩ := h2
      rw [bitRel_cap_iff] at hcap
      obtain ⟨he1, ⟨w, hw, hd1⟩, ha5⟩ := hcap
      obtain ⟨hc1, hl1, ha3⟩ := bitRel_idPorts Cat ws hemp _ _ _ _ hi1
      obtain ⟨he2, hl3, ha6⟩ := bitRel_idPorts Cat ws hemp _ _ _ _ hi3
      obtain ⟨hbt, v, hv, hm', ha2⟩ := bitRel_capPorts hemp (q :: ps) _ _ _ h4
      rw [length_flatMap_dualPorts] at hl1
      subst hbs hm hb2 hc2 he1 hd1 ha ha1 ha2 ha3 ha4 ha5 ha6
      subst c₁ e₂
      simp only [List.nil_append] at hm'
      have e1 : b₁ = v.reverse := List.append_inj_left hm' (by simp; omega)
      have e2 : d₂ = v := List.append_inj_right hm' (by simp; omega)
      subst e1 e2
      refine ⟨hbt, w ++ d₂, ?_, by simp, ?_⟩
      · simp only [List.length_append, List.flatMap_cons] at hv hw ⊢; omega
      · simp only [List.any_append, List.any_reverse, List.any_nil, Bool.or_false]
        generalize w.any id = x; generalize d₂.any id = y
        cases x <;> cases y <;> rfl

theorem bitRel_capPorts_of (hemp : portWordAt W (Cat.emptyAddr ws, false) = []) :
    ∀ (ps : List (ℕ × Bool)) (u : List Bool), u.length = (ps.flatMap (portWordAt W)).length →
      BitRel W (Cat.capPorts ws ps) (u.reverse ++ u) [] (u.any id)
  | [], u, hu => by
      rw [List.length_eq_zero_iff.mp (show u.length = 0 by simpa using hu)]
      exact bitRel_idPorts_of Cat ws hemp [] [] rfl
  | [p], u, hu => by
      rw [show Cat.capPorts ws [p] = .cap p from rfl, bitRel_cap_iff]
      exact ⟨rfl, ⟨u, by simpa using hu, rfl⟩, by simp⟩
  | p :: q :: ps, u, hu => by
      have hu' : u.length = (portWordAt W p).length + ((q :: ps).flatMap (portWordAt W)).length := by
        simpa using hu
      obtain ⟨w, v, rfl, hw⟩ : ∃ w v, u = w ++ v ∧ w.length = (portWordAt W p).length :=
        ⟨u.take (portWordAt W p).length, u.drop (portWordAt W p).length, (List.take_append_drop _ _).symm,
          by simp; omega⟩
      have hv : v.length = ((q :: ps).flatMap (portWordAt W)).length := by
        simp only [List.length_append] at hu'; omega
      rw [show Cat.capPorts ws (p :: q :: ps) = .comp (.tensor (Cat.idPorts ws (dualPorts (q :: ps)))
        (.tensor (.cap p) (Cat.idPorts ws (q :: ps)))) (Cat.capPorts ws (q :: ps)) from rfl, bitRel_comp_iff]
      refine ⟨v.reverse ++ ([] ++ v), (v.reverse.any id || ((w.reverse ++ w).any id || [].any id || v.any id)),
        v.any id, ?_, by simpa using bitRel_capPorts_of hemp (q :: ps) v hv, ?_⟩
      · rw [bitRel_tensor_iff]
        refine ⟨v.reverse, w.reverse ++ w ++ v, v.reverse, [] ++ v, v.reverse.any id,
          ((w.reverse ++ w).any id || [].any id || v.any id), by simp, rfl,
          bitRel_idPorts_of Cat ws hemp (dualPorts (q :: ps)) v.reverse
            (by rw [length_flatMap_dualPorts]; simpa using hv), ?_, rfl⟩
        rw [bitRel_tensor_iff]
        refine ⟨w.reverse ++ w, v, [], v, ((w.reverse ++ w).any id || [].any id), v.any id, rfl, rfl, ?_,
          bitRel_idPorts_of Cat ws hemp (q :: ps) v hv, rfl⟩
        rw [bitRel_cap_iff]; exact ⟨rfl, ⟨w, hw, rfl⟩, rfl⟩
      · simp only [List.any_append, List.any_reverse, List.any_nil, Bool.or_false]
        generalize w.any id = x; generalize v.any id = y
        cases x <;> cases y <;> rfl

end Ports

/-! ## The relation of `D⁺′` along composites -/

section Incl

variable {Cat ws}

theorem termBits_comp {f g : Term Letter (Piece P)} {bs bt : List Bool} {a : Bool} :
    termBits Cat ws (.comp f g) bs bt a ↔
      ∃ m a₁ a₂, termBits Cat ws f bs m a₁ ∧ termBits Cat ws g m bt a₂ ∧ a = (a₁ || a₂) := Iff.rfl

theorem termBits_tensor {f g : Term Letter (Piece P)} {bs bt : List Bool} {a : Bool} :
    termBits Cat ws (.tensor f g) bs bt a ↔ ∃ b₁ b₂ c₁ c₂ a₁ a₂, bs = b₁ ++ b₂ ∧ bt = c₁ ++ c₂ ∧
      termBits Cat ws f b₁ c₁ a₁ ∧ termBits Cat ws g b₂ c₂ a₂ ∧ a = (a₁ || a₂) := Iff.rfl

theorem termBits_ident {w : Word} {bs bt : List Bool} {a : Bool} :
    termBits Cat ws (.ident w) bs bt a ↔ bt = bs ∧ bs.length = w.length ∧ a = (bs.any id || bt.any id) := Iff.rfl

theorem termBits_atom_of {x : Piece P} (hx : x.kind ≠ .local) {bs bt : List Bool} {a : Bool} :
    termBits Cat ws (.atom x) bs bt a ↔ BitRel (Cat.plusProgram ws) x.expr bs bt a := by
  simp only [termBits, hx, ite_false]

theorem portWordAt_emptyAddr : portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false) = [] := by
  simp [portWordAt, Cat.word_emptyAddr ws]

variable (Cat ws) in
theorem bitsIncl_comp {f g : Term Letter (Piece P)} {x y : CExpr P.R.signature} (hf : BitsIncl Cat ws f x)
    (hg : BitsIncl Cat ws g y) : BitsIncl Cat ws (.comp f g) (.comp x y) := by
  intro bs bt a h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  obtain ⟨a₁', h1', i1⟩ := hf _ _ _ h1
  obtain ⟨a₂', h2', i2⟩ := hg _ _ _ h2
  refine ⟨a₁' || a₂', bitRel_comp_iff.mpr ⟨m, a₁', a₂', h1', h2', rfl⟩, fun ha => ?_⟩
  cases a₁ <;> cases a₂ <;> simp_all

variable (Cat ws) in
theorem bitsIncl_tensor {f g : Term Letter (Piece P)} {x y : CExpr P.R.signature} (hf : BitsIncl Cat ws f x)
    (hg : BitsIncl Cat ws g y) : BitsIncl Cat ws (.tensor f g) (.tensor x y) := by
  intro bs bt a h
  obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := termBits_tensor.mp h
  obtain ⟨a₁', h1', i1⟩ := hf _ _ _ h1
  obtain ⟨a₂', h2', i2⟩ := hg _ _ _ h2
  refine ⟨a₁' || a₂', bitRel_tensor_iff.mpr ⟨b₁, b₂, c₁, c₂, a₁', a₂', rfl, rfl, h1', h2', rfl⟩, fun ha => ?_⟩
  cases a₁ <;> cases a₂ <;> simp_all

variable (Cat ws) in
/-- **An identity of `D⁺′` is the identity on the ports of the same length.** -/
theorem bitsIncl_ident_idPorts {w : Word} {ps : List (ℕ × Bool)}
    (h : w.length = (ps.flatMap (portWordAt (Cat.plusProgram ws))).length) :
    BitsIncl Cat ws (.ident w) (Cat.idPorts ws ps) := by
  intro bs bt a hb
  obtain ⟨e, h1, rfl⟩ := termBits_ident.mp hb
  subst e
  exact ⟨bt.any id, bitRel_idPorts_of Cat ws portWordAt_emptyAddr ps bt (by rw [h1, h]),
    fun ha => by simpa using ha⟩

variable (Cat ws) in
/-- **A part other than a local tensor is its own expression.** -/
theorem bitsIncl_atom {x : Piece P} (hx : x.kind ≠ .local) : BitsIncl Cat ws (.atom x) x.expr :=
  fun _ _ a h => ⟨a, (termBits_atom_of hx).mp h, id⟩

variable (Cat ws) in
/-- **A construction (C1) with one disc** has the relation of its disc. -/
theorem bitsIncl_tensor_nil {t : Term Letter (Piece P)} {x : CExpr P.R.signature} (ht : BitsIncl Cat ws t x) :
    BitsIncl Cat ws (.tensor t (.ident [])) x := by
  intro bs bt a h
  obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := termBits_tensor.mp h
  obtain ⟨rfl, h3, rfl⟩ := termBits_ident.mp h2
  rw [List.length_eq_zero_iff.mp h3]
  obtain ⟨a₁', h1', i1⟩ := ht _ _ _ h1
  exact ⟨a₁', by simpa using h1', fun ha => i1 (by simpa using ha)⟩

end Incl

/-! ## A closing -/

/-- **A closing** (C3): the pairing of `Y Y^∨` by the cap of the node of `Y` after the disc of the content has the
relation of the cap after the expansion of the content. -/
theorem bitsIncl_close {Δ : Disc Letter (Piece P)} {x : CExpr P.R.signature} {c₁ d₂ : List Item} {Y : Word}
    {pp : Piece P} (hpp : pp.kind = .pairing) (hx : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) Δ) x) :
    BitsIncl Cat ws (Disc.term (plusKinds Cat ws) (.pairing Δ (discLetters Cat ws c₁) Y (discLetters Cat ws d₂) pp))
      (.comp x (.tensor (Cat.idPorts ws (Cat.ports ws c₁)) (.tensor pp.expr (Cat.idPorts ws (Cat.ports ws d₂))))) :=
  bitsIncl_comp Cat ws hx (bitsIncl_tensor Cat ws (bitsIncl_ident_idPorts Cat ws rfl)
    (bitsIncl_tensor Cat ws (bitsIncl_atom Cat ws (by rw [hpp]; decide)) (bitsIncl_ident_idPorts Cat ws rfl)))

/-! ## The wraps of a rotation -/

section Wrap

variable {Cat ws}

theorem length_dualStr_plus (X : Word) : (dualStr (plusKinds Cat ws) X).length = X.length := by
  simp [dualStr]

/-- **One wrap** (C2) by the cup of `X` around a disc: no bits at its source, and at its target the bits of the
disc between a list and its reverse. -/
theorem termBits_wrap {Δ : Disc Letter (Piece P)} {X : Word} {bs bt : List Bool} {a : Bool}
    (h : termBits Cat ws (Disc.term (plusKinds Cat ws) (.wrap [] X (.ident X) Δ)) bs bt a) :
    bs = [] ∧ ∃ v e a₀, termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) [] e a₀ ∧ bt = v ++ e ++ v.reverse ∧
      v.length = X.length ∧ (a = true → a₀ = true ∨ v.any id = true) := by
  rw [show Disc.term (plusKinds Cat ws) (.wrap [] X (.ident X) Δ) =
    .comp (.tensor (.ident []) (.atom ((plusKinds Cat ws).cup X)))
      (.comp (.tensor (.ident X) (.ident (dualStr (plusKinds Cat ws) X)))
        (.tensor (.ident X) (.tensor (Disc.term (plusKinds Cat ws) Δ) (.ident (dualStr (plusKinds Cat ws) X)))))
    from rfl] at h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, rfl, rfl, hi0, hcup, rfl⟩ := termBits_tensor.mp h1
  obtain ⟨hc, hb1, rfl⟩ := termBits_ident.mp hi0
  subst c₁
  obtain rfl : b₁ = [] := List.length_eq_zero_iff.mp hb1
  rw [termBits_atom_of (by simp [plusKinds])] at hcup
  obtain ⟨rfl, v, -, rfl, rfl⟩ := bitRel_cupPorts Cat ws portWordAt_emptyAddr _ _ _ _ hcup
  obtain ⟨m', a₅, a₆, h3, h4, rfl⟩ := termBits_comp.mp h2
  obtain ⟨d₁, d₂, e₁, e₂, a₇, a₈, hm, rfl, hi1, hi2, rfl⟩ := termBits_tensor.mp h3
  obtain ⟨he1, hd1, rfl⟩ := termBits_ident.mp hi1
  obtain ⟨he2, hd2, rfl⟩ := termBits_ident.mp hi2
  subst e₁ e₂
  rw [length_dualStr_plus] at hd2
  simp only [List.nil_append] at hm
  have hv : v.length = X.length := by
    have := congrArg List.length hm; simp only [List.length_append, List.length_reverse] at this; omega
  have e1 : d₁ = v := (List.append_inj_left hm (by omega)).symm
  have e2 : d₂ = v.reverse := (List.append_inj_right hm (by omega)).symm
  subst e1 e2
  obtain ⟨f₁, f₂₃, g₁, g₂₃, a₉, a₁₀, hm', rfl, hi3, h5, rfl⟩ := termBits_tensor.mp h4
  obtain ⟨hg1, hf1, rfl⟩ := termBits_ident.mp hi3
  subst g₁
  obtain ⟨f₂, f₃, g₂, g₃, a₁₁, a₁₂, rfl, rfl, hΔ, hi4, rfl⟩ := termBits_tensor.mp h5
  obtain ⟨hg3, hf3, rfl⟩ := termBits_ident.mp hi4
  subst g₃
  rw [length_dualStr_plus] at hf3
  have e3 : f₁ = d₁ := (List.append_inj_left hm' (by omega)).symm
  subst e3
  have e4 : f₂ ++ f₃ = f₁.reverse := (List.append_inj_right hm' rfl).symm
  have hf2 : f₂ = [] := by
    have := congrArg List.length e4; simp only [List.length_append, List.length_reverse] at this
    exact List.length_eq_zero_iff.mp (by omega)
  subst hf2
  simp only [List.nil_append] at e4
  subst e4
  refine ⟨rfl, f₁, g₂, a₁₁, hΔ, by simp, hv, fun ha => ?_⟩
  simp only [List.any_reverse, List.any_nil, Bool.false_or, Bool.or_self, Bool.or_eq_true] at ha ⊢
  tauto

/-- **The wraps of a disc by the duals of a list of items**: at the target the bits of the disc between a list of the
length of the items and its reverse. -/
theorem termBits_wrapItems : ∀ (l : List Item) (Δ : Disc Letter (Piece P)) (bs bt : List Bool) (a : Bool),
    termBits Cat ws (Disc.term (plusKinds Cat ws) (wrapItems Cat ws Δ l)) bs bt a →
    ∃ w e a₀, termBits Cat ws (Disc.term (plusKinds Cat ws) Δ) bs e a₀ ∧ bt = w ++ e ++ w.reverse ∧
      w.length = (discLetters Cat ws l).length ∧ (a = true → a₀ = true ∨ w.any id = true)
  | [], Δ, bs, bt, a, h => ⟨[], bt, a, h, by simp, rfl, fun ha => Or.inl ha⟩
  | it :: rest, Δ, bs, bt, a, h => by
      obtain ⟨w, e, a₀, h1, rfl, hw, ia⟩ := termBits_wrapItems rest _ bs bt a h
      obtain ⟨rfl, v, e', a₁, h2, rfl, hv, ib⟩ := termBits_wrap h1
      refine ⟨w ++ v, e', a₁, h2, by simp, ?_, fun ha => ?_⟩
      · rw [List.length_append, hw, hv, length_dualWord]
        simp [discLetters, PlusCatalogue.pws, PlusCatalogue.ports, List.flatMap_cons, List.flatMap_append]
        omega
      · simp only [List.any_append, Bool.or_eq_true] at ia ib ⊢
        tauto

end Wrap

/-! ## A rotation -/

section Rotate

variable {Cat ws}

/-- **A rotation by the first items `c₁` of the front** (C2, C3): the wraps by the duals of the items, then the
pairing of `Y^∨ Y`, have the relation of the cup of `Y^∨`, the content beside identities, and the cap of `Y`. -/
theorem bitsIncl_rotate {Δ : Disc Letter (Piece P)} {x : CExpr P.R.signature} {c₁ c₂ : List Item}
    (hx : BitsIncl Cat ws (Disc.term (plusKinds Cat ws) Δ) x) (hx0 : (runSrc (Cat.plusProgram ws) x 0).length = 0)
    (hY : Cat.Listed (discLetters Cat ws c₁)) :
    BitsIncl Cat ws (Disc.term (plusKinds Cat ws) (.pairing (wrapItems Cat ws Δ c₁) [] (WordNode.dualWord (discLetters Cat ws c₁))
        (discLetters Cat ws c₂ ++ discLetters Cat ws c₁)
        ⟨.pairing, Cat.capPorts ws (leafPorts Cat ws (discLetters Cat ws c₁)),
          WordNode.dualWord (discLetters Cat ws c₁) ++ discLetters Cat ws c₁, []⟩))
      (.comp (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))
        (.comp (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))) (.tensor x (Cat.idPorts ws (Cat.ports ws c₁))))
          (.tensor (Cat.capPorts ws (Cat.ports ws c₁)) (Cat.idPorts ws (Cat.ports ws c₂ ++ Cat.ports ws c₁))))) := by
  set Y := discLetters Cat ws c₁ with hYdef
  have hYl : Y.length = ((Cat.ports ws c₁).flatMap (portWordAt (Cat.plusProgram ws))).length := rfl
  intro bs bt a h
  obtain ⟨m, a₁, a₂, h1, h2, rfl⟩ := termBits_comp.mp h
  obtain ⟨w, e, a₀, hΔ, rfl, hw, ia⟩ := termBits_wrapItems c₁ Δ bs m a₁ h1
  rw [← hYdef] at hw
  obtain ⟨a₀', hxe, i0⟩ := hx _ _ _ hΔ
  have hbs : bs = [] := List.length_eq_zero_iff.mp (by rw [(bitRel_length _ hxe 0).1, hx0])
  subst hbs
  obtain ⟨b₁, b₂, c₁', c₂', a₃, a₄, hm, rfl, hi0, h3, rfl⟩ := termBits_tensor.mp h2
  obtain ⟨hc, hb1, rfl⟩ := termBits_ident.mp hi0
  subst c₁'
  obtain rfl : b₁ = [] := List.length_eq_zero_iff.mp hb1
  obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, rfl, rfl, hcap, hi1, rfl⟩ := termBits_tensor.mp h3
  rw [termBits_atom_of (by simp)] at hcap
  obtain ⟨rfl, z, hz, rfl, rfl⟩ := bitRel_capPorts Cat ws portWordAt_emptyAddr _ _ _ _ hcap
  obtain ⟨he, hd2, rfl⟩ := termBits_ident.mp hi1
  subst e₂
  have hzl : z.length = Y.length := by
    rw [hz]; have := pws_leafPorts (Cat := Cat) (ws := ws) Y hY
    exact congrArg List.length this
  simp only [List.nil_append, List.append_assoc] at hm
  have e1 : w = z.reverse := List.append_inj_left hm (by simp; omega)
  subst e1
  have e2 : e ++ z.reverse.reverse = z ++ d₂ := List.append_inj_right hm (by simp)
  rw [List.reverse_reverse] at e2
  have hwl : z.reverse.length = ((dualPorts (Cat.ports ws c₁)).flatMap (portWordAt (Cat.plusProgram ws))).length := by
    rw [length_flatMap_dualPorts, ← hYl, List.length_reverse, hzl]
  refine ⟨(z.reverse.any id || ((z.reverse.any id || (a₀' || z.any id)) || (z.any id || d₂.any id))), ?_, ?_⟩
  · rw [bitRel_comp_iff]
    refine ⟨z.reverse ++ z.reverse.reverse, z.reverse.any id, _, ?_, ?_, rfl⟩
    · exact bitRel_cupPorts_of Cat ws portWordAt_emptyAddr _ _ hwl
    · rw [bitRel_comp_iff]
      refine ⟨z.reverse ++ (e ++ z), (z.reverse.any id || (a₀' || z.any id)), (z.any id || d₂.any id), ?_, ?_, rfl⟩
      · rw [bitRel_tensor_iff]
        refine ⟨z.reverse, [] ++ z, z.reverse, e ++ z, z.reverse.any id, (a₀' || z.any id), by simp, rfl,
          bitRel_idPorts_of Cat ws portWordAt_emptyAddr _ _ hwl, ?_, rfl⟩
        rw [bitRel_tensor_iff]
        exact ⟨[], z, e, z, a₀', z.any id, rfl, rfl, hxe,
          bitRel_idPorts_of Cat ws portWordAt_emptyAddr _ _ (by rw [← hYl]; exact hzl), rfl⟩
      · rw [bitRel_tensor_iff]
        refine ⟨z.reverse ++ z, d₂, [], d₂, z.any id, d₂.any id, by rw [e2]; simp, rfl, ?_,
          bitRel_idPorts_of Cat ws portWordAt_emptyAddr _ _ ?_, rfl⟩
        · exact bitRel_capPorts_of Cat ws portWordAt_emptyAddr _ _ (by rw [← hYl]; exact hzl)
        · rw [hd2, List.flatMap_append, List.length_append, List.length_append, hYl]; rfl
  · intro ha
    simp only [List.any_reverse, List.any_nil, Bool.or_eq_true, Bool.false_or] at ha ia i0 ⊢
    tauto

end Rotate

end SymPlGH.Paper.Section14Composite
