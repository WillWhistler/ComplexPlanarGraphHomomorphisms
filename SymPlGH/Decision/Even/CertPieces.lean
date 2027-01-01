module

public import SymPlGH.Decision.Even.CertBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# The physical pieces of an even certificate tied to the roles

Section 42 (the pieces (PC1)–(PC5); a tree is a finite plane tree of COPY vertices, strips and
decoders on that strand joined along the physical legs, with bends allowed) and Theorem 42.1. The
seventh further identity of a shape carries the **piece roles** (`PRoles`): the kind of the strand `A_R` (the strand
`A_L` is the mark kind), the remainder `ℓ(x, b)` of every oriented table letter, and a tag for every piece of the
layout (`PTag`: binary COPY, nullary COPY, strip, decoder piece or counit, with its strand and its letter or
decoder). Every layout piece has the parent and slots its tag prescribes (`pieceShape`) and the tensor of its tag,
checked entry by entry against literal unit columns (`pcIds`):

* binary COPY on `A_s`: parent `A_s`, slots `[A_s, A_s]`, tensor `[p = c₁ = c₂]`;
* nullary COPY: parent `A_s`, no slots, tensor all ones;
* strip of the oriented letter `x` on `A_s`: parent `A_s`, slots `[ℓ(x̄), A_s, ℓ(x)]`,
  tensor `T(a·P·d + l·d + c, p) = conj(P_{s,x}(a·P + p, l·d + c))`;
* decoder piece of a decoder `D` of shore `s`: parent `A_s`, slots the remainders of its word, tensor `Dᴴ`;
* counit of `A_s`: no parent, slot `[A_s]`, tensor the column of ones.

Every required piece occurs (`pcOK`). These are the further identities `pcOf`, with laws `PcLaws` (`pcLaws_of`,
`pcLaws_of_extra`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Record.Direct Finset

/-- A piece tag: `(form, strand, index, orientation)`; the forms are `0` binary COPY, `1` nullary COPY, `2` strip of
the oriented letter `(index, orientation)`, `3` decoder piece of the decoder `index`, `4` counit. -/
abbrev PTag := ℕ × Bool × ℕ × Bool

/-- **The piece roles**: `(kind of A_R, remainders (ℓ(x, false), ℓ(x, true)) of the table letters, tags of the layout
pieces)`. -/
abbrev PRoles := ℕ × List (ℕ × ℕ) × List PTag

/-- `PRoles` has a primitive-recursive encoding. -/
instance primcodablePRoles : Primcodable PRoles := Primcodable.prod (α := ℕ) (β := List (ℕ × ℕ) × List PTag)

/-- The number carried by the seventh further identity of a shape. -/
def header7 (s : Shape) : ℕ :=
  match s.extra.getD 6 ([], []) with
  | (t :: _, _) => t.2.2
  | _ => 0

/-- **The piece roles read from a shape.** -/
def pRolesOf (s : Shape) : PRoles := (Encodable.decode (α := PRoles) (header7 s)).getD default

namespace PRoles
variable (Q : PRoles)
/-- The kind of a strand (`false` the strand `A_L`, the mark kind). -/
def kind (lay : EvenLayout) (sh : Bool) : ℕ := if sh then Q.1 else lay.mk
/-- The remainder of an oriented table letter. -/
def rem (a : Letter) : ℕ := if a.2 then (Q.2.1.getD a.1 (0, 0)).2 else (Q.2.1.getD a.1 (0, 0)).1
/-- The tag of a layout piece. -/
def tag (i : ℕ) : PTag := Q.2.2.getD i default
end PRoles

variable (s : Shape) (lay : EvenLayout) (R : EvenRoles) (Q : PRoles)

/-- **The parent and slot codes prescribed by a tag.** -/
def pieceShape (t : PTag) : ℕ × List ℕ :=
  let k := Q.kind lay t.2.1
  match t.1 with
  | 0 => (k + 1, [2 * k, 2 * k])
  | 1 => (k + 1, [])
  | 2 => (k + 1, [2 * Q.rem (t.2.2.1, !t.2.2.2) + 1, 2 * k, 2 * Q.rem (t.2.2.1, t.2.2.2) + 1])
  | 3 => (k + 1, (R.decoders.getD t.2.2.1 default).2.2.1.map fun a => 2 * Q.rem a + 1)
  | _ => (0, [2 * k])

/-- The tensor identities of a piece with the tensor slot `T` and the tag `t`. -/
def pcTensorIds (T : ℕ) (t : PTag) : List (List MTok × List MTok) :=
  let P := lay.P
  let u := uq s lay
  match t.1 with
  | 0 => (List.range P).flatMap fun c₁ => (List.range P).flatMap fun c₂ => (List.range P).map fun p =>
      (entUV (uqq s lay) u (slotTok T) (c₁ * P + c₂) p, if c₁ = p ∧ c₂ = p then [(1, 1, 0)] else zeroToks 1)
  | 1 => (List.range P).map fun p => (bin (slotTok T) (slotTok (u p)) 2, [(1, 1, 0)])
  | 2 =>
    let x : Letter := (t.2.2.1, t.2.2.2)
    let d := R.dim t.2.2.1
    (List.range d).flatMap fun a => (List.range P).flatMap fun l => (List.range d).flatMap fun c =>
      (List.range P).map fun p =>
        (entUV (R.unitSlots (d * P * d)) u (slotTok T) (a * P * d + l * d + c) p,
          entUV (R.unitSlots (d * P)) (R.unitSlots (P * d)) (slotTok (R.slot t.2.1 x)) (a * P + p) (l * d + c))
  | 3 =>
    let D := R.decoders.getD t.2.2.1 default
    transIds (wdim R D.2.2.1) P u (R.unitSlots (wdim R D.2.2.1)) T D.2.2.2
  | _ => (List.range P).map fun p => (rowToks (u p) T, [(1, 1, 0)])

/-- At root colour p, take the adjoint of the row on the ordered input slots.
All the equations compare scalars. This also works for the real COPY entries. -/
def pcPair (e : List MTok × List MTok) : List MTok × List MTok :=
  (e.1, e.2 ++ [(4, 0, 0)])

/-- The piece pairing identity forces the scalar value of one program to be the conjugate of the
    other. -/
theorem pc_entry {mat : ℕ → FM} {rows cols : ℕ → ℕ} {F G : FM} {X Y : List MTok}
    (hx : Ev (fOps mat) rows cols X (1,1,F)) (hy : Ev (fOps mat) rows cols Y (1,1,G))
    (h : PairAt mat rows cols (pcPair (X,Y))) : F 0 0 = star (G 0 0) := by
  have e := pairAt_entry hx hy.adj h 0 zero_lt_one 0 zero_lt_one
  simpa [fOps, fadj] using e

/-- **The identities of the pieces.** -/
def pcIds : List (List MTok × List MTok) :=
  ((List.range lay.pieces.length).flatMap fun i => pcTensorIds s lay R (pslot (lay.pieces.getD i default)) (Q.tag i)).map pcPair

/-- The size of the tensor of a tag. -/
def tagSize (t : PTag) : ℕ × ℕ :=
  match t.1 with
  | 0 => (lay.P * lay.P, lay.P)
  | 1 => (1, lay.P)
  | 2 => (R.dim t.2.2.1 * lay.P * R.dim t.2.2.1, lay.P)
  | 3 => (wdim R (R.decoders.getD t.2.2.1 default).2.2.1, lay.P)
  | _ => (lay.P, 1)

/-- Literal unit columns of every size used by a tag. -/
def tagUnits (t : PTag) : Bool :=
  match t.1 with
  | 2 => [R.dim t.2.2.1 * lay.P * R.dim t.2.2.1, R.dim t.2.2.1 * lay.P, lay.P * R.dim t.2.2.1].all fun n =>
      (List.range n).all fun a => unitSlotB s (R.unitSlots n a) n a
  | 3 => (List.range (wdim R (R.decoders.getD t.2.2.1 default).2.2.1)).all fun a =>
      unitSlotB s (R.unitSlots (wdim R (R.decoders.getD t.2.2.1 default).2.2.1) a)
        (wdim R (R.decoders.getD t.2.2.1 default).2.2.1) a
  | _ => true

/-- The index condition of a tag. -/
def tagIdx (t : PTag) : Bool :=
  match t.1 with
  | 2 => decide (t.2.2.1 < R.letters.length)
  | 3 => decide (t.2.2.1 < R.decoders.length) && decide ((R.decoders.getD t.2.2.1 default).2.1 = t.2.1)
  | n => decide (n ≤ 4)

/-- **The piece roles are well formed and complete.** -/
def pcOK : Bool :=
  rolesOK s lay R && decide (Q.1 < lay.kinds.length) && decide (lay.kd Q.1 = lay.P) &&
  decide (Q.2.1.length = R.letters.length) &&
  ((List.range R.letters.length).all fun x => [false, true].all fun b =>
    decide (Q.rem (x, b) < s.nrem) && decide (s.dim (Q.rem (x, b)) = R.dim x)) &&
  decide (Q.2.2.length = lay.pieces.length) &&
  ((List.range lay.pieces.length).all fun i =>
    decide (((lay.pieces.getD i default).1, (lay.pieces.getD i default).2.1) = pieceShape lay R Q (Q.tag i)) &&
    tagIdx R (Q.tag i) && tagUnits s lay R (Q.tag i) &&
    slotSizeB s (pslot (lay.pieces.getD i default)) (tagSize lay R (Q.tag i)).1 (tagSize lay R (Q.tag i)).2) &&
  ([false, true].all fun sh => [0, 1, 4].all fun f => Q.2.2.any fun t => decide (t.1 = f) && decide (t.2.1 = sh)) &&
  ([false, true].all fun sh => (List.range R.letters.length).all fun x => [false, true].all fun b =>
    Q.2.2.any fun t => decide (t = (2, sh, x, b))) &&
  ((List.range R.decoders.length).all fun j =>
    Q.2.2.any fun t => decide (t = (3, (R.decoders.getD j default).2.1, j, false)))

/-- **The further identities of the pieces.** -/
def pcOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  if pcOK s lay (rolesOf s) (pRolesOf s) then pcIds s lay (rolesOf s) (pRolesOf s) else [badId]

variable (A : ℕ → FM)

/-- The tensor of a layout piece. -/
abbrev pcT (i : ℕ) : FM := (evenAug s lay).mat A (pslot (lay.pieces.getD i default))

/-- **The laws of the pieces.** -/
structure PcLaws : Prop where
  kindR : Q.1 < lay.kinds.length ∧ lay.kd Q.1 = lay.P
  rem : ∀ x < R.letters.length, ∀ b, Q.rem (x, b) < s.nrem ∧ s.dim (Q.rem (x, b)) = R.dim x
  tagged : Q.2.2.length = lay.pieces.length
  shape : ∀ i < lay.pieces.length,
    ((lay.pieces.getD i default).1, (lay.pieces.getD i default).2.1) = pieceShape lay R Q (Q.tag i)
  copy2 : ∀ i < lay.pieces.length, (Q.tag i).1 = 0 → ∀ c₁ < lay.P, ∀ c₂ < lay.P, ∀ p < lay.P,
    pcT s lay A i (c₁ * lay.P + c₂) p = if c₁ = p ∧ c₂ = p then 1 else 0
  copy0 : ∀ i < lay.pieces.length, (Q.tag i).1 = 1 → ∀ p < lay.P, pcT s lay A i 0 p = 1
  strip : ∀ i < lay.pieces.length, (Q.tag i).1 = 2 → (Q.tag i).2.2.1 < R.letters.length ∧
    ∀ a < R.dim (Q.tag i).2.2.1, ∀ l < lay.P, ∀ c < R.dim (Q.tag i).2.2.1, ∀ p < lay.P,
      pcT s lay A i (a * lay.P * R.dim (Q.tag i).2.2.1 + l * R.dim (Q.tag i).2.2.1 + c) p =
        star (passR s lay A R (Q.tag i).2.1 ((Q.tag i).2.2.1, (Q.tag i).2.2.2) p l a c)
  dec : ∀ i < lay.pieces.length, (Q.tag i).1 = 3 → (Q.tag i).2.2.1 < R.decoders.length ∧
    (R.decoders.getD (Q.tag i).2.2.1 default).2.1 = (Q.tag i).2.1 ∧
    ∀ z < wdim R (R.decoders.getD (Q.tag i).2.2.1 default).2.2.1, ∀ p < lay.P,
      pcT s lay A i z p = star ((evenAug s lay).mat A (R.decoders.getD (Q.tag i).2.2.1 default).2.2.2 p z)
  counit : ∀ i < lay.pieces.length, (Q.tag i).1 = 4 → ∀ p < lay.P, pcT s lay A i p 0 = 1
  coverCopy : ∀ sh, ∀ f ∈ [0, 1, 4], ∃ t ∈ Q.2.2, t.1 = f ∧ t.2.1 = sh
  coverStrip : ∀ sh, ∀ x < R.letters.length, ∀ b, (2, sh, x, b) ∈ Q.2.2
  coverDec : ∀ j < R.decoders.length, (3, (R.decoders.getD j default).2.1, j, false) ∈ Q.2.2

variable {s lay R Q A}

/-- **The laws of the pieces from their identities.** -/
theorem pcLaws_of {L : List ℝ} (hl : (evenAug s lay).Lits L A) (hok : pcOK s lay R Q = true)
    (h : ∀ e ∈ pcIds s lay R Q, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    PcLaws s lay R Q A := by
  simp only [pcOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.any_eq_true,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hk1⟩, hk2⟩, hlen⟩, hrem⟩, htl⟩, hpc⟩, hcc⟩, hcs⟩, hcd⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨hP, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  have mem : ∀ i < lay.pieces.length, ∀ e ∈ pcTensorIds s lay R (pslot (lay.pieces.getD i default)) (Q.tag i),
      PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols (pcPair e) :=
    fun i hi e he => h _ (List.mem_map.2 ⟨e, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, he⟩, rfl⟩)
  have sl : ∀ {k r c : ℕ}, (evenAug s lay).rows k = r ∧ (evenAug s lay).cols k = c →
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok k)
        (r, c, (evenAug s lay).mat A k) := fun hk =>
    ev_slotS (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) hk
  have szT : ∀ i < lay.pieces.length, (evenAug s lay).rows (pslot (lay.pieces.getD i default)) =
      (tagSize lay R (Q.tag i)).1 ∧ (evenAug s lay).cols (pslot (lay.pieces.getD i default)) = (tagSize lay R (Q.tag i)).2 :=
    fun i hi => slotSize_aug (hpc i hi).2
  refine ⟨⟨hk1, hk2⟩, fun x hx b => ?_, htl, fun i hi => (hpc i hi).1.1.1, ?copy2, ?copy0, ?strip, ?dec, ?counit,
    ?cc, ?cs, ?cd⟩
  · have := hrem x hx
    cases b
    exacts [this.1, this.2]
  case copy2 =>
    intro i hi ht c₁ hc₁ c₂ hc₂ p hp
    have hT := szT i hi
    simp only [tagSize, ht] at hT
    have hm : (entUV (uqq s lay) (uq s lay) (slotTok (pslot (lay.pieces.getD i default))) (c₁ * lay.P + c₂) p,
        if c₁ = p ∧ c₂ = p then [((1, 1, 0) : MTok)] else zeroToks 1) ∈
        pcTensorIds s lay R (pslot (lay.pieces.getD i default)) (Q.tag i) := by
      simp only [pcTensorIds, ht]
      exact List.mem_flatMap.2 ⟨c₁, List.mem_range.2 hc₁, List.mem_flatMap.2 ⟨c₂, List.mem_range.2 hc₂,
        List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩⟩
    have hidx : c₁ * lay.P + c₂ < lay.P * lay.P := by nlinarith
    obtain ⟨X, eX, vX⟩ := ev_entry (hv _ hidx) (hu p hp) hT hidx hp
    by_cases hc : c₁ = p ∧ c₂ = p
    · have hc' : (c₁ = p ∧ c₂ = p) = True := eq_true hc
      have hm' := hm
      simp only [hc', ↓reduceIte] at hm'
      have := pc_entry eX (ev_id 1) (mem i hi _ hm')
      rw [vX] at this
      simp only [hc', ↓reduceIte]
      simpa [fOps, fid, pcT] using this
    · have hc' : (c₁ = p ∧ c₂ = p) = False := eq_false hc
      have hm' := hm
      simp only [hc', ↓reduceIte] at hm'
      have := pc_entry eX (ev_zeroToks 1) (mem i hi _ hm')
      rw [vX] at this
      simp only [hc', ↓reduceIte]
      simpa [fOps, pcT] using this
  case copy0 =>
    intro i hi ht p hp
    have hT := szT i hi
    simp only [tagSize, ht] at hT
    have hm : (bin (slotTok (pslot (lay.pieces.getD i default))) (slotTok (uq s lay p)) 2, [((1, 1, 0) : MTok)]) ∈
        pcTensorIds s lay R (pslot (lay.pieces.getD i default)) (Q.tag i) := by
      simp only [pcTensorIds, ht]
      exact List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩
    have := pc_entry (ev_colToks (hu p hp) hT) (ev_id 1) (mem i hi _ hm)
    rw [col_entry hp zero_lt_one] at this
    simpa [fOps, fid, pcT] using this
  case counit =>
    intro i hi ht p hp
    have hT := szT i hi
    have ht' : (Q.tag i).1 = 4 := ht
    simp only [tagSize, ht'] at hT
    have hm : (rowToks (uq s lay p) (pslot (lay.pieces.getD i default)), [((1, 1, 0) : MTok)]) ∈
        pcTensorIds s lay R (pslot (lay.pieces.getD i default)) (Q.tag i) := by
      simp only [pcTensorIds, ht']
      exact List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩
    have := pc_entry (ev_rowToks (hu p hp) hT) (ev_id 1) (mem i hi _ hm)
    rw [row_entry hp _ 0 zero_lt_one] at this
    simpa [fOps, fid, pcT] using this
  case strip =>
    intro i hi ht
    have hT := szT i hi
    simp only [tagSize, ht] at hT
    have hidx := (hpc i hi).1.1.2
    simp only [tagIdx, ht, decide_eq_true_eq] at hidx
    have hun := (hpc i hi).1.2
    simp only [tagUnits, ht, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hun
    obtain ⟨u1, u2, u3⟩ := hun
    refine ⟨hidx, fun a ha l hl' c hc p hp => ?_⟩
    set d := R.dim (Q.tag i).2.2.1
    have hm : (entUV (R.unitSlots (d * lay.P * d)) (uq s lay) (slotTok (pslot (lay.pieces.getD i default)))
        (a * lay.P * d + l * d + c) p,
        entUV (R.unitSlots (d * lay.P)) (R.unitSlots (lay.P * d)) (slotTok (R.slot (Q.tag i).2.1
          ((Q.tag i).2.2.1, (Q.tag i).2.2.2))) (a * lay.P + p) (l * d + c)) ∈
        pcTensorIds s lay R (pslot (lay.pieces.getD i default)) (Q.tag i) := by
      simp only [pcTensorIds, ht]
      exact List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, List.mem_flatMap.2 ⟨l, List.mem_range.2 hl',
        List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩⟩⟩
    have i1 : a * lay.P * d + l * d + c < d * lay.P * d := by
      have : a * lay.P * d + l * d + c < (a * lay.P + l + 1) * d := by nlinarith
      calc _ < (a * lay.P + l + 1) * d := this
        _ ≤ d * lay.P * d := Nat.mul_le_mul_right _ (by nlinarith)
    have i2 : a * lay.P + p < d * lay.P := by nlinarith
    have i3 : l * d + c < lay.P * d := by nlinarith
    obtain ⟨X, eX, vX⟩ := ev_entry (unitSlot_aug hl (u1 _ i1)) (hu p hp) hT i1 hp
    have hsz := slotSizes_of_rolesOK hR (W := [((Q.tag i).2.2.1, (Q.tag i).2.2.2)])
      (fun a' ha' => by simp at ha'; rw [ha']; exact hidx) (Q.tag i).2.1 _ (List.mem_singleton_self _)
    obtain ⟨Y, eY, vY⟩ := ev_entry (unitSlot_aug hl (u2 _ i2)) (unitSlot_aug hl (u3 _ i3))
      ⟨hsz.1.trans (by ring), hsz.2.trans (by ring)⟩ i2 i3
    have := pc_entry eX eY (mem i hi _ hm)
    rw [vX, vY] at this
    show (evenAug s lay).mat A (pslot (lay.pieces.getD i default)) _ _ = _
    rw [this]
    have ha' : a < R.dim (Q.tag i).2.2.1 := ha
    have hc' : c < R.dim (Q.tag i).2.2.1 := hc
    simp only [passR, hbOf, passBlock, hp, hl', ha', hc', and_self, ↓reduceIte]
    rfl
  case dec =>
    intro i hi ht
    have hT := szT i hi
    simp only [tagSize, ht] at hT
    have hidx := (hpc i hi).1.1.2
    simp only [tagIdx, ht, Bool.and_eq_true, decide_eq_true_eq] at hidx
    have hun := (hpc i hi).1.2
    simp only [tagUnits, ht, List.all_eq_true, List.mem_range] at hun
    have hDm : R.decoders.getD (Q.tag i).2.2.1 default ∈ R.decoders := by
      rw [List.getD_eq_getElem _ _ hidx.1]; exact List.getElem_mem _
    obtain ⟨hDs, -⟩ := hdec _ hDm
    refine ⟨hidx.1, hidx.2, fun z hz p hp => ?_⟩
    obtain ⟨X, eX, vX⟩ := ev_entry (hu p hp) (unitSlot_aug hl (hun z hz)) (slotSize_aug hDs) hp hz
    obtain ⟨Y, eY, vY⟩ := ev_entry (unitSlot_aug hl (hun z hz)) (hu p hp) hT hz hp
    have eq := pc_entry eX eY (mem i hi _ (by
      simp only [pcTensorIds, ht, transIds]
      exact List.mem_flatMap.2 ⟨z, List.mem_range.2 hz, List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩⟩))
    rw [vX, vY] at eq
    simpa [pcT] using (congrArg star eq).symm
  case cc =>
    intro sh f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    have : (∃ t ∈ Q.2.2, t.1 = 0 ∧ t.2.1 = sh) ∧ (∃ t ∈ Q.2.2, t.1 = 1 ∧ t.2.1 = sh) ∧
        ∃ t ∈ Q.2.2, t.1 = 4 ∧ t.2.1 = sh := by
      cases sh
      · exact hcc.1
      · exact hcc.2
    rcases hf with rfl | rfl | rfl
    · obtain ⟨t, ht, h1, h2⟩ := this.1; exact ⟨t, ht, h1, h2⟩
    · obtain ⟨t, ht, h1, h2⟩ := this.2.1; exact ⟨t, ht, h1, h2⟩
    · obtain ⟨t, ht, h1, h2⟩ := this.2.2; exact ⟨t, ht, h1, h2⟩
  case cs =>
    intro sh x hx b
    have : (∃ t ∈ Q.2.2, t = (2, sh, x, false)) ∧ ∃ t ∈ Q.2.2, t = (2, sh, x, true) := by
      cases sh
      · exact hcs.1 x hx
      · exact hcs.2 x hx
    cases b
    · obtain ⟨t, ht, rfl⟩ := this.1; exact ht
    · obtain ⟨t, ht, rfl⟩ := this.2; exact ht
  case cd =>
    intro j hj
    obtain ⟨t, ht, rfl⟩ := hcd j hj
    exact ht

/-- **The laws of the pieces at a passing certificate.** -/
theorem pcLaws_of_extra {more : MoreIds} (hpc : ∀ c cc s lay, ∀ e ∈ pcOf c cc s lay, e ∈ more c cc s lay)
    {c : SheetCode} {cc : Option CycCode} {L : List ℝ} {s : Shape} {A : ℕ → FM}
    (hv : evenValid more c cc s = true) (hl : (evenAug s (layOf s)).Lits L A) (hex : (evenAug s (layOf s)).Extra A) :
    PcLaws s (layOf s) (rolesOf s) (pRolesOf s) A := by
  have hm := evenValid_more hv
  have hx : ∀ e ∈ s.extra, PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
    hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ he))
  by_cases hok : pcOK s (layOf s) (rolesOf s) (pRolesOf s) = true
  · refine pcLaws_of hl hok fun e he => hx e (hm e (hpc _ _ _ _ e ?_))
    simp only [pcOf, hok, ↓reduceIte]
    exact he
  · exfalso
    have hb : badId ∈ s.extra := hm badId (hpc _ _ _ _ _ (by simp [pcOf, hok]))
    obtain ⟨r, c', F, G, h1, -⟩ := hx badId hb
    simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
