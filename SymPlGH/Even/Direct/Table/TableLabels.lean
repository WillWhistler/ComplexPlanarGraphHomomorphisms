module

public import SymPlGH.Even.Direct.PassageTable

/-!
# The labels of the replay table

See Section 14 (every finite table is fixed with the datum; the
physical part and the old part) and Lemmas 14.13, 14.20 and 14.22. The coupons of the replay table
are named by natural numbers:

* the physical coupons COPY `0`, `P` `1`, `Q` `2`, the strips of `A_L` and `A_R` `3`, `4`, the transport `5`;
* every other coupon by `6` plus its place in a finite type `TableLabel Bank St Cat`, where `Bank s` are the
  currents of the bank of the shore `s`, `St s` the normalized vertex states of the shore `s` (Lemma 14.13), and
  `Cat` the fixed coupons of the entrance completed by Lemma 14.20:
  - old coupons: the vacua (Lemma 14.13), the current products and their adjoints (Section 14), the completed
    coupons, the current cups (Section 14);
  - decoders of the shore `s`: the field decoders `k'_f` (Lemmas 14.13 and 14.21), the decoders of the inverse
    currents of the vacua (Section 14), the constant decoder (Section 14);
  - charts of the shore `s`: the inclusion `j_M` of the current of a vacuum and its unnormalised form
    (Lemmas 14.20 and 14.22).

The old letters are numbered `0, …, n - 1` (the keys); the physical letters `A_L`, `A_R` and the host are
`n`, `n + 1`, `n + 2` (`tablePhysicalLabels`).

* `TableLabel`, `TableLabel.equivSum`: the labels and their finite type.
* `TableLabel.number`, `number_injective`, `six_le_number`: the numbering.
* `TableLabel.IsOld`, `IsDecoder`, `isChart`, and the lists `oldLabelList`, `decoderList`, `chartList`.
* `tablePhysicalLabels`, `tablePhysicalLabels_distinct`, `tableStrip`, `tableTransportLabel`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-- **The labels of the replay table** besides the physical coupons, the strips and the transport. -/
inductive TableLabel (Bank St : Bool → Type) (Cat : Type) : Type
  /-- The vacuum of a current of the bank of the shore `s` (for Lemma 14.13); an old coupon. -/
  | vacuum (s : Bool) (M : Bank s)
  /-- The coisometry `R₁₂` of two currents of the bank of the shore `s` (for Lemma 14.13); an old coupon. -/
  | product (s : Bool) (M₁ M₂ : Bank s)
  /-- Its adjoint `R₁₂^*` (for Lemma 14.13); an old coupon. -/
  | productAdjoint (s : Bool) (M₁ M₂ : Bank s)
  /-- A fixed coupon of the entrance, completed by Lemma 14.20 (Lemma 14.20); an old coupon. -/
  | completed (c : Cat)
  /-- The field decoder `k'_f` of a normalized vertex state of the shore `s` (for Lemma 14.13). -/
  | fieldDecoder (s : Bool) (n : St s)
  /-- The decoder of the inverse current of the vacuum of `M` (for Lemma 14.13). -/
  | vacuumDecoder (s : Bool) (M : Bank s)
  /-- The constant decoder `1 ↦ η` of the shore `s` (for Lemma 14.13). -/
  | unitDecoder (s : Bool)
  /-- The orthonormal chart `j_M` of the current of the vacuum of `M` (for Lemma 14.13). -/
  | chart (s : Bool) (M : Bank s)
  /-- The unnormalised chart `d_Q^(-1/2) j_M` (for Lemma 14.13). -/
  | chartRaw (s : Bool) (M : Bank s)
  /-- The current cup `coev_N` of the current `M` of the bank of the shore `s` (for Lemma 14.13): a bounded
  coupon, at whose legs strands end (Section 14); an old coupon. -/
  | currentCup (s : Bool) (M : Bank s)

namespace TableLabel

variable {Bank St : Bool → Type} {Cat : Type}

/-- The labels as a sum of finite types. -/
abbrev Sum (Bank St : Bool → Type) (Cat : Type) : Type :=
  (Σ s, Bank s) ⊕ (Σ s, Bank s × Bank s) ⊕ (Σ s, Bank s × Bank s) ⊕ Cat ⊕ (Σ s, St s) ⊕ (Σ s, Bank s) ⊕ Bool ⊕
    (Σ s, Bank s) ⊕ (Σ s, Bank s) ⊕ (Σ s, Bank s)

/-- The labels are the sum of their kinds. -/
def equivSum : TableLabel Bank St Cat ≃ Sum Bank St Cat where
  toFun
    | vacuum s M => .inl ⟨s, M⟩
    | product s M₁ M₂ => .inr (.inl ⟨s, M₁, M₂⟩)
    | productAdjoint s M₁ M₂ => .inr (.inr (.inl ⟨s, M₁, M₂⟩))
    | completed c => .inr (.inr (.inr (.inl c)))
    | fieldDecoder s n => .inr (.inr (.inr (.inr (.inl ⟨s, n⟩))))
    | vacuumDecoder s M => .inr (.inr (.inr (.inr (.inr (.inl ⟨s, M⟩)))))
    | unitDecoder s => .inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))
    | chart s M => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, M⟩)))))))
    | chartRaw s M => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, M⟩))))))))
    | currentCup s M => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, M⟩))))))))
  invFun
    | .inl ⟨s, M⟩ => vacuum s M
    | .inr (.inl ⟨s, M₁, M₂⟩) => product s M₁ M₂
    | .inr (.inr (.inl ⟨s, M₁, M₂⟩)) => productAdjoint s M₁ M₂
    | .inr (.inr (.inr (.inl c))) => completed c
    | .inr (.inr (.inr (.inr (.inl ⟨s, n⟩)))) => fieldDecoder s n
    | .inr (.inr (.inr (.inr (.inr (.inl ⟨s, M⟩))))) => vacuumDecoder s M
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl s)))))) => unitDecoder s
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, M⟩))))))) => chart s M
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, M⟩)))))))) => chartRaw s M
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨s, M⟩)))))))) => currentCup s M
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with ⟨s, M⟩ | ⟨s, M₁, M₂⟩ | ⟨s, M₁, M₂⟩ | c | ⟨s, n⟩ | ⟨s, M⟩ | s | ⟨s, M⟩ | ⟨s, M⟩ | ⟨s, M⟩ <;> rfl

variable [∀ s, Fintype (Bank s)] [∀ s, Fintype (St s)] [Fintype Cat]

instance : Fintype (TableLabel Bank St Cat) := Fintype.ofEquiv _ equivSum.symm

/-- The number of a label: `6` plus its place in the finite type of labels. -/
def number (l : TableLabel Bank St Cat) : ℕ := 6 + (Fintype.equivFin (TableLabel Bank St Cat) l).val

/-- The numbering of the table labels is injective. -/
theorem number_injective : Function.Injective (number (Bank := Bank) (St := St) (Cat := Cat)) := by
  intro l l' h
  simp only [number, Nat.add_left_cancel_iff] at h
  exact (Fintype.equivFin _).injective (Fin.ext h)

/-- Every table label number is at least six. -/
theorem six_le_number (l : TableLabel Bank St Cat) : 6 ≤ number l := Nat.le_add_right 6 _

/-- An old coupon: a vacuum, a current product or its adjoint, a completed coupon, or a current cup. -/
def IsOld : TableLabel Bank St Cat → Bool
  | vacuum _ _ | product _ _ _ | productAdjoint _ _ _ | completed _ | currentCup _ _ => true
  | _ => false

/-- A decoder of the shore `s`. -/
def IsDecoder (s : Bool) : TableLabel Bank St Cat → Bool
  | fieldDecoder s' _ | vacuumDecoder s' _ | unitDecoder s' => s' == s
  | _ => false

/-- A chart of the shore `s`. -/
def isChart (s : Bool) : TableLabel Bank St Cat → Bool
  | chart s' _ | chartRaw s' _ => s' == s
  | _ => false

/-- A vacuum of the shore `s`. -/
def isVacuum (s : Bool) : TableLabel Bank St Cat → Bool
  | vacuum s' _ => s' == s
  | _ => false

/-- The numbers of the labels with a given property. -/
def numbersWhere (p : TableLabel Bank St Cat → Bool) : List ℕ :=
  ((Finset.univ : Finset (TableLabel Bank St Cat)).filter (fun l => p l = true)).toList.map number

/-- A number is in the filtered numbers exactly when it numbers a label satisfying `p`. -/
theorem mem_numbersWhere (p : TableLabel Bank St Cat → Bool) (x : ℕ) :
    x ∈ numbersWhere p ↔ ∃ l, p l = true ∧ number l = x := by
  simp [numbersWhere]

/-- The old labels. -/
def oldLabelList : List ℕ := numbersWhere (IsOld (Bank := Bank) (St := St) (Cat := Cat))

/-- The decoders of the shore `s`. -/
def decoderList (s : Bool) : List ℕ := numbersWhere (IsDecoder (Bank := Bank) (St := St) (Cat := Cat) s)

/-- The charts of the shore `s`. -/
def chartList (s : Bool) : List ℕ := numbersWhere (isChart (Bank := Bank) (St := St) (Cat := Cat) s)

/-- The vacua of the shore `s`. -/
def vacuumList (s : Bool) : List ℕ := numbersWhere (isVacuum (Bank := Bank) (St := St) (Cat := Cat) s)

/-- A number of a label of one kind is no number of a label of a kind excluded by it. -/
theorem not_mem_numbersWhere_of {p p' : TableLabel Bank St Cat → Bool} (apart : ∀ l, p l = true → p' l = false)
    {x : ℕ} (hx : x ∈ numbersWhere p) : x ∉ numbersWhere p' := by
  rw [mem_numbersWhere] at hx ⊢
  rintro ⟨l', hl', rfl⟩
  obtain ⟨l, hl, e⟩ := hx
  rw [number_injective e] at hl
  rw [apart l' hl] at hl'
  exact Bool.false_ne_true hl'

end TableLabel

/-- The physical letters and coupons of the replay table with `n` old letters: the strands and the host are
the letters `n`, `n + 1`, `n + 2`, COPY and the corners the labels `0`, `1`, `2`. -/
def tablePhysicalLabels (n : ℕ) : PhysicalLabels where
  strandL := n
  strandR := n + 1
  host := n + 2
  copy := 0
  cornerP := 1
  cornerQ := 2

/-- The physical labels of the table are distinct. -/
theorem tablePhysicalLabels_distinct (n : ℕ) : (tablePhysicalLabels n).Distinct :=
  ⟨by simp [tablePhysicalLabels], by simp [tablePhysicalLabels], by simp [tablePhysicalLabels]⟩

/-- The strip coupons: `3` for `A_L`, `4` for `A_R`. -/
def tableStrip (s : Bool) : ℕ := if s then 4 else 3

/-- The transport label. -/
def tableTransportLabel : ℕ := 5

end SymPlGH.Record.Direct
