module

public import SymPlGH.Evaluation.Odd.Record.WordSnake
public import SymPlGH.Evaluation.Odd.Record.StandardBends

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire letter of the record and the identification of the pair letters

Lemma 15.17 ( `S := eF_A(V)`, `S_c := z_c F_R(V)`, `C_c := S_c S_c^v`), Lemma 15.7 (an actual isometry
`V → V^v ⊗ V` inserting the normalised dual seed on the left, and its genuine dual for
`V^v`, replace every edge by a word of pairs `V^v ⊗ V` and `V ⊗ V^v`), Lemma 15.17
(the `Y_(ij)`, with the middle positions `c`, sum to `I` on the physical pair `V^v ⊗ V`).

The letters of a record datum are the pairs of Lemma 15.7. The wire letter `V` and its dual are adjoined
here as two further letters, in front of the old ones (`RecordDatum.adjoinWire`), with the same reference;
every field of the reference and of the old letters is then definitionally that of the given datum.

* `WireLetters R`: the coordinates of `V` and `V^v` (dimension, sorts, passages, readers, cups, caps).
* `RecordDatum.adjoinWire`: the record datum with `V` (letter `wire`) and `V^v` (letter `wireDual`)
  adjoined; the old letter `b` is `wemb b`.
* `WireLetters.Laws`: the clauses of `RecordDatum.Laws` at the two wire letters; `adjoinWire_laws`,
  `adjoinWire_snake`, `adjoinWire_standardBends` give the laws of the extended datum.
* `RecordDatum.omate`: the mate of an opened map, bent through the nested cups and caps.
* `WireDatum`: the identification of every pair letter `b` with its range in the two-letter wire word
  (`pairWord`), an isometric bimodule map (W1), (W2), carrying the cup of `b` to the compressed nested cup of
  the wire word (W3), the identification of the dual pair letter being the mate of the adjoint (W4).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The coordinates of the wire letter `V` and its dual `V^v`** (Lemma 15.17): the dimension, the sorts read
on them, the two passages, the readers of the two letters, and the cups and caps of the two letters with
their duals. -/
structure WireLetters where
  dim : ℕ
  /-- The sort read on `V`. -/
  sort : R.sorts
  /-- The sort read on `V^v`. -/
  sortDual : R.sorts
  /-- The passage `c_V : R ⊗ V → V ⊗ R`. -/
  pass : Matrix (Fin dim × Fin R.rdim) (Fin R.rdim × Fin dim) L.K
  /-- The passage `c_{V^v} : R ⊗ V^v → V^v ⊗ R`. -/
  passDual : Matrix (Fin dim × Fin R.rdim) (Fin R.rdim × Fin dim) L.K
  /-- The reader systems of `V` and `V^v`: the slots of their sorts unless given. -/
  readerSys : ReaderSystem R.slots sort := ReaderSystem.ofSort R.slots sort
  readerSysDual : ReaderSystem R.slots sortDual := ReaderSystem.ofSort R.slots sortDual
  /-- The readers of `V`. -/
  reader : Fin readerSys.n → Matrix (Fin R.rdim × Fin dim) (Fin R.rdim × Fin dim) L.K
  /-- The readers of `V^v`. -/
  readerDual : Fin readerSysDual.n → Matrix (Fin R.rdim × Fin dim) (Fin R.rdim × Fin dim) L.K
  /-- The cup `[] → V V^v`. -/
  cup : Matrix (Fin dim × (Fin dim × Unit)) Unit L.K
  /-- The cup `[] → V^v V`. -/
  cupDual : Matrix (Fin dim × (Fin dim × Unit)) Unit L.K
  /-- The cap `V^v V → []`. -/
  cap : Matrix Unit (Fin dim × (Fin dim × Unit)) L.K
  /-- The cap `V V^v → []`. -/
  capDual : Matrix Unit (Fin dim × (Fin dim × Unit)) L.K

variable {R}

/-- The wire letter `V` among the letters of the extended datum. -/
def wire : Fin (R.letters + 2) := 0

/-- The dual wire letter `V^v` among the letters of the extended datum. -/
def wireDual : Fin (R.letters + 2) := (0 : Fin (R.letters + 1)).succ

/-- The old letter `b` among the letters of the extended datum. -/
def wemb (b : Fin R.letters) : Fin (R.letters + 2) := b.succ.succ

variable (R) in
/-- The duals of the extended datum. -/
def wdual : Fin (R.letters + 2) → Fin (R.letters + 2) :=
  Fin.cases wireDual (Fin.cases wire fun b => wemb (R.dual b))

namespace WireLetters

variable (W : R.WireLetters)

/-- The letter dimensions of the extended datum. -/
def xdim : Fin (R.letters + 2) → ℕ := Fin.cases W.dim (Fin.cases W.dim R.letterDim)


/-- The sorts read on the letters of the extended datum. -/
def xsort : Fin (R.letters + 2) → R.sorts := Fin.cases W.sort (Fin.cases W.sortDual R.letterSort)

/-- The passages of the extended datum. -/
def xpass : (a : Fin (R.letters + 2)) →
    Matrix (Fin (W.xdim a) × Fin R.rdim) (Fin R.rdim × Fin (W.xdim a)) L.K :=
  Fin.cases W.pass (Fin.cases W.passDual R.passage)

/-- The reader systems of the extended datum: those of the wire letters and of the old letters. -/
def xreaderSys : (a : Fin (R.letters + 2)) → ReaderSystem R.slots (W.xsort a) :=
  Fin.cases (motive := fun a => ReaderSystem R.slots (W.xsort a)) W.readerSys
    (Fin.cases (motive := fun a => ReaderSystem R.slots (W.xsort a.succ)) W.readerSysDual R.readerSys)

/-- The readers of the extended datum. -/
def xreader : (a : Fin (R.letters + 2)) → Fin (W.xreaderSys a).n →
    Matrix (Fin R.rdim × Fin (W.xdim a)) (Fin R.rdim × Fin (W.xdim a)) L.K :=
  Fin.cases W.reader (Fin.cases W.readerDual R.reader)

/-- The cups of the extended datum. -/
def xcup : (a : Fin (R.letters + 2)) → Matrix (WordIdx W.xdim [a, R.wdual a]) (WordIdx W.xdim []) L.K :=
  Fin.cases W.cup (Fin.cases W.cupDual R.cup)

/-- The caps of the extended datum. -/
def xcap : (a : Fin (R.letters + 2)) → Matrix (WordIdx W.xdim []) (WordIdx W.xdim [R.wdual a, a]) L.K :=
  Fin.cases W.cap (Fin.cases W.capDual R.cap)

/-- The words of the old letters, read in the extended datum. -/
def wordEquiv : ∀ w : List (Fin R.letters), WordIdx R.letterDim w ≃ WordIdx W.xdim (w.map wemb)
  | [] => Equiv.refl _
  | _ :: w => Equiv.prodCongr (Equiv.refl _) (wordEquiv w)

end WireLetters

/-- **The record datum with the wire letter adjoined** (Lemma 15.17): the letters `V`, `V^v` in front of the
old letters, the same reference, the same coupons. -/
abbrev adjoinWire (W : R.WireLetters) : RecordDatum L where
  sorts := R.sorts
  slots := R.slots
  rdim := R.rdim
  mul := R.mul
  unit := R.unit
  slotAction := R.slotAction
  letters := R.letters + 2
  letterDim := W.xdim
  dual := R.wdual
  letterSort := W.xsort
  readerSys := W.xreaderSys
  passage := W.xpass
  reader := W.xreader
  coupons := R.coupons
  couponIn k := (R.couponIn k).map wemb
  couponOut k := (R.couponOut k).map wemb
  coupon k := (R.coupon k).submatrix (W.wordEquiv (R.couponOut k)).symm (W.wordEquiv (R.couponIn k)).symm
  cup := W.xcup
  cap := W.xcap
  root := R.root
  reading := R.reading
  conj := R.conj

variable (W : R.WireLetters)

/-- An embedded letter has its original dimension. -/
@[simp] theorem adjoinWire_dim_wemb (b : Fin R.letters) : (R.adjoinWire W).letterDim (wemb b) = R.letterDim b :=
  rfl

/-- The dual of an embedded letter is the embedded dual. -/
@[simp] theorem adjoinWire_dual_wemb (b : Fin R.letters) : (R.adjoinWire W).dual (wemb b) = wemb (R.dual b) :=
  rfl

/-- The dual of the wire is the dual wire. -/
@[simp] theorem adjoinWire_dual_wire : (R.adjoinWire W).dual wire = wireDual := rfl

/-- The dual of the dual wire is the wire. -/
@[simp] theorem adjoinWire_dual_wireDual : (R.adjoinWire W).dual wireDual = wire := rfl

/-- A letter of the extended datum is a wire letter or an old letter. -/
theorem wire_cases (a : Fin (R.letters + 2)) : a = wire ∨ a = wireDual ∨ ∃ b, a = wemb b := by
  refine Fin.cases (Or.inl rfl) (fun a' => ?_) a
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun b => Or.inr (Or.inr ⟨b, rfl⟩)) a'

/-- **The laws of the wire letters**: the clauses of `RecordDatum.Laws` at `V` and `V^v` (passages
unitary, product and unit laws, slot naturality; readers bimodule projections summing to one and
transported by the slot permutations; cups and caps natural). -/
structure WireLetters.Laws (W : R.WireLetters) : Prop where
  passage_unitary_left : ∀ a ∈ [wire, wireDual],
    (R.adjoinWire W).adj ((R.adjoinWire W).passage a) * (R.adjoinWire W).passage a = 1
  passage_unitary_right : ∀ a ∈ [wire, wireDual],
    (R.adjoinWire W).passage a * (R.adjoinWire W).adj ((R.adjoinWire W).passage a) = 1
  passage_mul : ∀ a ∈ [wire, wireDual], ∀ y' v x y y'',
    ∑ t, (R.adjoinWire W).passage a (y', v) (t, y) * (R.adjoinWire W).mul t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, (R.adjoinWire W).passage a (y₁, s) (y'', y) * (R.adjoinWire W).passage a (y', t) (x, y₁) *
        (R.adjoinWire W).mul v (t, s)
  passage_unit : ∀ a ∈ [wire, wireDual], ∀ y' v y, ∑ u, (R.adjoinWire W).unit u *
      (R.adjoinWire W).passage a (y', v) (u, y) = if y' = y then (R.adjoinWire W).unit v else 0
  passage_slotAction : ∀ a ∈ [wire, wireDual], ∀ g y' v u y,
    ∑ t, (R.adjoinWire W).passage a (y', v) (t, y) * (R.adjoinWire W).slotAction g t u =
      ∑ t, (R.adjoinWire W).slotAction g v t * (R.adjoinWire W).passage a (y', t) (u, y)
  reader_left : ∀ a ∈ [wire, wireDual], ∀ i p a₀ b₀ y,
    ∑ t, (R.adjoinWire W).reader a i p (t, y) * (R.adjoinWire W).mul t (a₀, b₀) =
      ∑ s, ∑ y₁, (R.adjoinWire W).mul p.1 (a₀, s) * (if y₁ = p.2 then 1 else 0) *
        (R.adjoinWire W).reader a i (s, y₁) (b₀, y)
  reader_right : ∀ a ∈ [wire, wireDual], ∀ i,
    (R.adjoinWire W).reader a i * (R.adjoinWire W).rightAct a =
      (R.adjoinWire W).rightAct a * ((R.adjoinWire W).reader a i ⊗ₖ 1)
  reader_herm : ∀ a ∈ [wire, wireDual], ∀ i,
    (R.adjoinWire W).adj ((R.adjoinWire W).reader a i) = (R.adjoinWire W).reader a i
  reader_orth : ∀ a ∈ [wire, wireDual], ∀ i j,
    (R.adjoinWire W).reader a i * (R.adjoinWire W).reader a j = if i = j then (R.adjoinWire W).reader a i else 0
  reader_sum : ∀ a ∈ [wire, wireDual], ∑ i, (R.adjoinWire W).reader a i = 1
  reader_slotAction : ∀ a ∈ [wire, wireDual], ∀ i (g : (R.adjoinWire W).Perms),
    ((R.adjoinWire W).slotAction g ⊗ₖ (1 : Matrix (Fin ((R.adjoinWire W).letterDim a))
        (Fin ((R.adjoinWire W).letterDim a)) L.K)) * (R.adjoinWire W).reader a i =
      (R.adjoinWire W).reader a ((R.adjoinWire W).readerAct g a i) *
        ((R.adjoinWire W).slotAction g ⊗ₖ (1 : Matrix (Fin ((R.adjoinWire W).letterDim a))
          (Fin ((R.adjoinWire W).letterDim a)) L.K))
  cup_natural : ∀ a ∈ [wire, wireDual], ∀ (p : (R.adjoinWire W).Reg × Unit)
      (q : WordIdx (R.adjoinWire W).letterDim [a, (R.adjoinWire W).dual a] × (R.adjoinWire W).Reg),
    ∑ x, wordC (R.adjoinWire W).passage [a, (R.adjoinWire W).dual a] q (p.1, x) * (R.adjoinWire W).cup a x p.2 =
      ∑ y, (R.adjoinWire W).cup a q.1 y * wordC (R.adjoinWire W).passage [] (y, q.2) p
  cap_natural : ∀ a ∈ [wire, wireDual],
    ∀ (p : (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim [(R.adjoinWire W).dual a, a])
      (q : Unit × (R.adjoinWire W).Reg),
    ∑ x, wordC (R.adjoinWire W).passage [] q (p.1, x) * (R.adjoinWire W).cap a x p.2 =
      ∑ y, (R.adjoinWire W).cap a q.1 y * wordC (R.adjoinWire W).passage [(R.adjoinWire W).dual a, a] (y, q.2) p
  /-- The snake identities of `V` and `V^v`. -/
  snake_left : ∀ a ∈ [wire, wireDual], ∀ (x x' : Fin ((R.adjoinWire W).letterDim a)),
    ∑ y : Fin ((R.adjoinWire W).letterDim ((R.adjoinWire W).dual a)),
      (R.adjoinWire W).cup a (x, (y, ())) () * (R.adjoinWire W).cap a () (y, (x', ())) = if x = x' then 1 else 0
  snake_right : ∀ a ∈ [wire, wireDual], ∀ (y y' : Fin ((R.adjoinWire W).letterDim ((R.adjoinWire W).dual a))),
    ∑ x : Fin ((R.adjoinWire W).letterDim a),
      (R.adjoinWire W).cap a () (y, (x, ())) * (R.adjoinWire W).cup a (x, (y', ())) () = if y = y' then 1 else 0
  /-- The bends of `V` and `V^v` are standard (Lemma 15.17). -/
  standard : ∀ a ∈ [wire, wireDual], ∀ (y : Fin ((R.adjoinWire W).letterDim ((R.adjoinWire W).dual a)))
    (x : Fin ((R.adjoinWire W).letterDim a)),
    (R.adjoinWire W).cap a () (y, (x, ())) = (R.adjoinWire W).conj ((R.adjoinWire W).cup a (x, (y, ())) ())

variable {W}

/-- A statement about every letter of the extended datum follows from the wire letters and the old ones. -/
theorem forall_letter {P : Fin (R.letters + 2) → Prop} (hw : ∀ a ∈ [wire, wireDual], P a)
    (ho : ∀ b, P (wemb b)) : ∀ a, P a := by
  intro a
  rcases wire_cases a with rfl | rfl | ⟨b, rfl⟩
  · exact hw _ (by simp)
  · exact hw _ (by simp)
  · exact ho b

/-- **The laws of the extended datum.** -/
theorem adjoinWire_laws (laws : R.Laws) (hW : W.Laws) : (R.adjoinWire W).Laws where
  conj_embedding := laws.conj_embedding
  mul_assoc := laws.mul_assoc
  unit_mul := laws.unit_mul
  mul_unit := laws.mul_unit
  special := laws.special
  frobenius := laws.frobenius
  slotAction_one := laws.slotAction_one
  slotAction_mul := laws.slotAction_mul
  slotAction_unitary := laws.slotAction_unitary
  slotAction_mul_hom := laws.slotAction_mul_hom
  slotAction_unit := laws.slotAction_unit
  pi_orth := laws.pi_orth
  pi_complete := laws.pi_complete
  passage_unitary_left := forall_letter hW.passage_unitary_left laws.passage_unitary_left
  passage_unitary_right := forall_letter hW.passage_unitary_right laws.passage_unitary_right
  passage_mul := forall_letter hW.passage_mul laws.passage_mul
  passage_unit := forall_letter hW.passage_unit laws.passage_unit
  passage_slotAction := forall_letter hW.passage_slotAction laws.passage_slotAction
  reader_left := forall_letter hW.reader_left laws.reader_left
  reader_right := forall_letter hW.reader_right laws.reader_right
  reader_herm := forall_letter hW.reader_herm laws.reader_herm
  reader_orth := forall_letter hW.reader_orth laws.reader_orth
  reader_sum := forall_letter hW.reader_sum laws.reader_sum
  reader_slotAction := forall_letter hW.reader_slotAction laws.reader_slotAction
  cup_natural := forall_letter hW.cup_natural laws.cup_natural
  cap_natural := forall_letter hW.cap_natural laws.cap_natural
  root_central := laws.root_central
  root_idem := laws.root_idem
  reading_mul := laws.reading_mul
  reading_unit := laws.reading_unit
  reading_star := laws.reading_star
  reading_root := laws.reading_root

/-- **The snake identities of the extended datum.** -/
theorem adjoinWire_snake (hs : R.Snake) (hW : W.Laws) : (R.adjoinWire W).Snake where
  snake_left := forall_letter hW.snake_left hs.snake_left
  snake_right := forall_letter hW.snake_right hs.snake_right

/-- **The bends of the extended datum are standard.** -/
theorem adjoinWire_standardBends (hb : R.StandardBends) (hW : W.Laws) : (R.adjoinWire W).StandardBends :=
  forall_letter hW.standard hb

/-! ## Completions are determined by their plain maps -/

section Injective

variable (laws : R.Laws)

end Injective

/-! ## The mate of an opened map -/

section Mate

variable (laws : R.Laws)

/-- **The mate of an opened map** `g : u → v`: the map `v^v → u^v` obtained by bending `g` through the nested
cap of `v` and the nested cup of `u`. -/
def omate {u v : List (Fin R.letters)} (g : R.OMap u v) : R.OMap (R.revDual v) (R.revDual u) :=
  ocomp laws
    (ocast R (List.append_assoc _ _ _) (List.nil_append _)
      (otensor laws (capWord laws v) (oid laws (R.revDual u))))
    (ocomp laws (otensor laws (oid laws (R.revDual v)) (otensor laws g (oid laws (R.revDual u))))
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (R.revDual v)) (cupWord laws u))))

end Mate

/-! ## The wire datum -/

/-- The two-letter wire word of a pair letter: `V^v V` when `orient b`, `V V^v` otherwise (Lemma 15.7). -/
def pairWord (orient : Fin R.letters → Bool) (b : Fin R.letters) : List (Fin (R.letters + 2)) :=
  if orient b then [wireDual, wire] else [wire, wireDual]

/-- The reversed dual of the wire word of a pair letter is the wire word of the dual pair letter. -/
theorem revDual_pairWord (orient : Fin R.letters → Bool) (b : Fin R.letters)
    (h : orient (R.dual b) = orient b) :
    (R.adjoinWire W).revDual (pairWord orient b) = pairWord orient (R.dual b) := by
  unfold pairWord
  rw [h]
  split <;> rfl

end RecordDatum

open RecordDatum

/-- **The wire datum of Lemma 15.17**: the wire letter `V` and its dual adjoined to the record datum
(`RecordDatum.adjoinWire`), and the identification `iso b` of every pair letter `b` with its range in the
two-letter wire word, with
* (W1) `iso b` is an isometry (Lemma 15.7: an actual isometry `V → V^v ⊗ V`; Lemma 15.17: the `Y_(ij)`
  sum to `I` on the physical pair `V^v ⊗ V`, so the range is a summand);
* (W2) `iso b` is a bimodule map, compatible with the passages of `b` and of its wire word (Lemma 15.17);
* (W3) the cup of `b` is carried to the nested cup of the wire word, compressed by the range projection of
  `iso b` on the first factor (Lemma 15.7: the genuine dual of the isometry for `V^v`);
* (W4) the identification of the dual pair letter is the mate of the adjoint (Lemma 15.7: the
  isometries and their adjoints are composed into the coupons at the two ends of every segment). -/
structure WireDatum {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) where
  /-- The wire letter and its dual. -/
  W : R.WireLetters
  wlaws : W.Laws
  /-- Which orientation each pair letter has: `V^v V` (`true`) or `V V^v` (`false`). -/
  orient : Fin R.letters → Bool
  orient_dual : ∀ b, orient (R.dual b) = orient b
  /-- The identification of a pair letter with its range in the wire word. -/
  iso : ∀ b, (R.adjoinWire W).OMap [wemb b] (pairWord orient b)
  /-- (W1) -/
  iso_isom : ∀ b, ocomp (adjoinWire_laws laws wlaws) (oadj (adjoinWire_laws laws wlaws) (iso b)) (iso b) =
    oid (adjoinWire_laws laws wlaws) [wemb b]
  /-- (W2) -/
  iso_bimod : ∀ b, (R.adjoinWire W).OBimod (adjoinWire_laws laws wlaws) (iso b)
  /-- (W3) -/
  iso_cup : ∀ b, ocomp (adjoinWire_laws laws wlaws)
      (otensor (adjoinWire_laws laws wlaws) (iso b) (iso (R.dual b)))
      (ocast (R.adjoinWire W) rfl (show [wemb b, (R.adjoinWire W).dual (wemb b)] = [wemb b] ++ [wemb (R.dual b)] from rfl)
        (ocup (adjoinWire_laws laws wlaws) (wemb b))) =
    ocast (R.adjoinWire W) rfl (by rw [revDual_pairWord orient b (orient_dual b)])
      (ocomp (adjoinWire_laws laws wlaws)
        (otensor (adjoinWire_laws laws wlaws)
          (ocomp (adjoinWire_laws laws wlaws) (iso b) (oadj (adjoinWire_laws laws wlaws) (iso b)))
          (oid (adjoinWire_laws laws wlaws) ((R.adjoinWire W).revDual (pairWord orient b))))
        (cupWord (adjoinWire_laws laws wlaws) (pairWord orient b)))
  /-- (W4) -/
  iso_dual : ∀ b, iso (R.dual b) =
    ocast (R.adjoinWire W) (show (R.adjoinWire W).revDual [wemb b] = [wemb (R.dual b)] from rfl)
      (revDual_pairWord orient b (orient_dual b))
      (omate (adjoinWire_laws laws wlaws) (oadj (adjoinWire_laws laws wlaws) (iso b)))

end SymPlGH.Evaluation.Odd.Record
