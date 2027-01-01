module

public import SymPlGH.Even.Direct.TwistZstar
public import SymPlGH.Core.MalTsevCompactness
public import SymPlGH.Evaluation.Odd.Record.LiftedTopWords
public import SymPlGH.Evaluation.Odd.Record.TwistSortFrame
public import SymPlGH.Evaluation.Odd.Record.Row.RowNodes
public import SymPlGH.Evaluation.Odd.Record.TurnValues
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut
public import SymPlGH.Evaluation.Odd.Record.Row.RowPositions

/-!
# The fibres of labels commuting with the operation, and the top labels of the nodes

Section 12 (the position `p(z)` of a letter is a slot image of a group word commuting with `phi_kappa`, so equality of
its values is a congruence, and the same holds for the value `h(z)` in `G` of a group word, read coordinatewise),
Section 14 (a position computed from a start by lists and inverse lists is a homomorphism on `Z`; the stored lists
compose in the semidirect product).

A label of the tuples with values in the slot permutations of a frame commutes with the operation on a domain
(`TwistOperation.CommutesOn`) when its values at three tuples of the domain and at their combination commute
(`TwistOperation.Commutes`). Such a label has preserved fibres, a permutation commuting with three copies of itself
being itself (`TwistOperation.eq_of_commutes_self`, `fibre_preserved_of_commutes`, `fibre₂_preserved_of_commutes`).
The labels commuting with the operation form a group (`CommutesOn.one`, `CommutesOn.mul`), so the root word and the
value of a group word at such labels commute with it (`CommutesOn.rootListAt`, `CommutesOn.groupWordValue`); the lists
of the occurrences of a layout read on a preserved domain of points do (`TwistLayout.lists_commute`), and an allowed
list of a closed layout commutes with three copies of itself (`TwistLayout.commutes_diag_of_allowed`).

At the nodes of the text, on the frame of a set `Φ` of sorts kept by the twists:

* `RecordDatum.sortFrameList_mul`, `frameListOf`, `listFrameHom`, `frameList_listHom_mul`, `frameListOf_one`,
  `frameList_listHom_pairValue`, `sortFrameList_rootListAt`: the stored lists read on the frame compose in the
  semidirect product, and the frame list of the value of a group word or of a root word of stored lists is the value of
  the word at their frame lists;
* `topFrame_commutesOn`: **the top frame list of a node commutes with the operation** when the frame lists of the
  occurrences of its node do, the top label with its twist being the root word of the stored lists of its occurrences
  (`twSlotList_topCL_eq_rootListAt`);
* `rowVisits_slice`, `rowVisits_expands`, `topFrame_commutesOn_visits`: a node reached from the root reads a slice of
  the variables of the root, its subterm expands, and its top frame list commutes with the operation when the frame
  lists of the occurrences of the root do.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH
open SymPlGH.Evaluation.Odd.Record (CouponSignature)

variable {d : ℕ} {σ : SlotFrame d} {operation : Fin d → Fin d → Fin d → Fin d}

namespace TwistOperation

variable (hop : TwistOperation σ operation) (hinj : Function.Injective σ.label)

include hinj in
/-- **A list commuting with three copies of a list is that list** (Mal'tsev idempotence, injective labels). -/
theorem eq_of_commutes_self {W W' : Equiv.Perm σ.Slot} (h : hop.Commutes (W, W, W, W')) : W' = W := by
  obtain ⟨_, _, _, _, _, hl⟩ := h
  have idem : ∀ y, operation y y y = y := fun y => hop.malTsev.1 y y
  refine Equiv.ext fun x => hinj ?_
  have e := hl x x x x rfl rfl rfl (idem _).symm
  simpa only [idem] using e

/-- **A label of the tuples commutes with the operation on a domain**: its values at three tuples of the domain and at
their combination commute. -/
def CommutesOn {N : ℕ} (D : (Fin N → Fin d) → Prop) (F : (Fin N → Fin d) → Equiv.Perm σ.Slot) : Prop :=
  ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → hop.Commutes (F z₁, F z₂, F z₃, F fun i => operation (z₁ i) (z₂ i) (z₃ i))

variable {hop} {N : ℕ} {D : (Fin N → Fin d) → Prop}

include hinj in
/-- The identity label commutes with the operation. -/
theorem CommutesOn.one : hop.CommutesOn D fun _ => 1 :=
  fun _ _ _ _ _ _ => (hop.commuting hinj).one_mem

include hinj in
/-- **The labels commuting with the operation are closed under products** (Section 14: the commuting lists form a
group). -/
theorem CommutesOn.mul {F F' : (Fin N → Fin d) → Equiv.Perm σ.Slot} (h : hop.CommutesOn D F)
    (h' : hop.CommutesOn D F') : hop.CommutesOn D fun z => F z * F' z :=
  fun z₁ z₂ z₃ d₁ d₂ d₃ => (hop.commuting hinj).mul_mem (h z₁ z₂ z₃ d₁ d₂ d₃) (h' z₁ z₂ z₃ d₁ d₂ d₃)

/-- A label equal on a preserved domain to a label commuting with the operation commutes with it. -/
theorem CommutesOn.congr {F F' : (Fin N → Fin d) → Equiv.Perm σ.Slot} (hD : PreservesRelation operation D)
    (e : ∀ z, D z → F z = F' z) (h : hop.CommutesOn D F') : hop.CommutesOn D F := by
  intro z₁ z₂ z₃ d₁ d₂ d₃
  rw [e z₁ d₁, e z₂ d₂, e z₃ d₃, e _ (hD _ _ _ d₁ d₂ d₃)]
  exact h z₁ z₂ z₃ d₁ d₂ d₃

include hinj in
/-- **The root word of labels commuting with the operation commutes with it** (Sections 12 and 14). -/
theorem CommutesOn.rootListAt {n : ℕ} {S : CouponSignature n} {F : (Fin N → Fin d) → ℕ → Equiv.Perm σ.Slot}
    (h : ∀ j, hop.CommutesOn D fun z => F z j) :
    ∀ (c : CExpr S) (base : ℕ), hop.CommutesOn D fun z => CExpr.rootListAt c (F z) base
  | .occ _, base => h base
  | .read _, _ => CommutesOn.one hinj
  | .table _ _ _, _ => CommutesOn.one hinj
  | .identity _, _ => CommutesOn.one hinj
  | .cup _, _ => CommutesOn.one hinj
  | .cap _, _ => CommutesOn.one hinj
  | .select _, _ => CommutesOn.one hinj
  | .comp f g, base => CommutesOn.mul hinj (CommutesOn.rootListAt h g _) (CommutesOn.rootListAt h f base)
  | .tensor f g, base => CommutesOn.mul hinj (CommutesOn.rootListAt h f base) (CommutesOn.rootListAt h g _)

include hinj in
/-- **The value of a group word at labels commuting with the operation commutes with it** (Sections 12 and 14: a
group word is a straight-line program of products and inverses, and the commuting quadruples form a subgroup). -/
theorem CommutesOn.groupWordValue {F : (Fin N → Fin d) → ℕ → Equiv.Perm σ.Slot}
    (h : ∀ j, hop.CommutesOn D fun z => F z j) (words : List GroupWordNode) (i : ℕ) :
    hop.CommutesOn D fun z => SymPlGH.Record.Direct.groupWordValue words (F z) i := by
  intro z₁ z₂ z₃ d₁ d₂ d₃
  let Fq : ℕ → Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot × Equiv.Perm σ.Slot :=
    fun j => (F z₁ j, F z₂ j, F z₃ j, F (fun x => operation (z₁ x) (z₂ x) (z₃ x)) j)
  have mem := groupWordValue_mem (hop.commuting hinj) words Fq (fun j => h j z₁ z₂ z₃ d₁ d₂ d₃) i
  have p1 := map_groupWordValue (MonoidHom.fst _ _) words Fq i
  have p2 := map_groupWordValue ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)) words Fq i
  have p3 := map_groupWordValue ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))) words Fq i
  have p4 := map_groupWordValue ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))) words Fq i
  rw [show SymPlGH.Record.Direct.groupWordValue words Fq i = (_, _, _, _) from
    Prod.ext p1 (Prod.ext p2 (Prod.ext p3 p4))] at mem
  exact mem

end TwistOperation

variable (hop : TwistOperation σ operation) (hinj : Function.Injective σ.label)

namespace TwistLayout

variable {n : ℕ} (L : TwistLayout σ n)

include hinj in
/-- **The list of an occurrence commutes with the operation** on a preserved domain of points read with lists (Section
14): at the combination of three such points the list of every occurrence is the combination of its lists at the
three points. -/
theorem lists_commute (closed : hop.Closed L) {D : (Fin n → Fin d) → Prop} (hD : PreservesRelation operation D)
    (lists : (Fin n → Fin d) → Fin L.occurrences → Equiv.Perm σ.Slot)
    (hreads : ∀ z, D z → ∃ pos, L.Reads z (lists z) pos) (f : Fin L.occurrences) :
    hop.CommutesOn D fun z => lists z f := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  obtain ⟨p₁, r₁⟩ := hreads z₁ h₁
  obtain ⟨p₂, r₂⟩ := hreads z₂ h₂
  obtain ⟨p₃, r₃⟩ := hreads z₃ h₃
  obtain ⟨l, hl, hq⟩ := L.reads_combine hop hinj closed r₁ r₂ r₃
  obtain ⟨p, r⟩ := hreads _ (hD _ _ _ h₁ h₂ h₃)
  obtain ⟨el, -⟩ := TwistLayout.Reads.unique hinj hl r
  subst el
  have hf := hq f
  simp only [TwistLayout.quad, TwistLayout.leafOf, f.isLt, ↓reduceDIte, Fin.eta] at hf
  exact hf

include hinj in
/-- **An allowed list of a closed layout commutes with three copies of itself** (Section 14): the combination of three
copies of an allowed list is an allowed list commuting with them, which is the list itself
(`TwistOperation.eq_of_commutes_self`). -/
theorem commutes_diag_of_allowed (closed : hop.Closed L) {f : Fin L.occurrences} {W : Equiv.Perm σ.Slot}
    (hW : W ∈ L.allowed f) : hop.Commutes (W, W, W, W) := by
  obtain ⟨l, hl, hlab⟩ := closed.allowed f W W W hW hW hW
  have hc : hop.Commutes (W, W, W, l) := ⟨L.codeMap f, L.allowed_code f W hW, L.allowed_code f W hW,
    L.allowed_code f W hW, L.allowed_code f l hl, closed.action f W W W l hW hW hW hl hlab⟩
  rw [TwistOperation.eq_of_commutes_self hop hinj hc] at hc
  exact hc

end TwistLayout

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr TwistOperation CompressedExpansion OExpr WordProgram)
open SymPlGH

/-! ## Frame lists of root words -/

section Frames

variable {L : ExactFieldPresentation} (R : RecordDatum L) {q : ℕ} (hq : R.slotWidth ≤ q) (Φ : Finset R.sorts)

/-- The frame list of a permutation depends only on the permutation. -/
theorem RecordDatum.sortFrameList_congr {P Q : Equiv.Perm (Σ s, Fin (R.slots s))} (e : P = Q)
    (hP : ∀ x, (P x).1 ∈ Φ ↔ x.1 ∈ Φ) (hQ : ∀ x, (Q x).1 ∈ Φ ↔ x.1 ∈ Φ) :
    R.sortFrameList hq Φ P hP = R.sortFrameList hq Φ Q hQ := by
  subst e
  rfl

variable {R} {H : Type} [Group H] (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (hτ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)

/-- **The stored list of a label and a twist read on the frame of `Φ`** (Section 14). -/
def frameListOf (g : R.Perms) (t : H) : Equiv.Perm (R.sortFrame hq Φ).Slot :=
  R.sortFrameList hq Φ (twSlotList τ g t) (twSlotList_mem_iff τ g t (hτ t))

variable {act : H → R.Perms → R.Perms} (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t)
  (hmul : ∀ t u, τ (t * u) = τ t * τ u)

include hτ in
/-- The list of a pair of the semidirect product keeps the sorts of `Φ`. -/
theorem listHom_mem_iff (x : R.Perms ⋊[SymPlGH.Record.Direct.actHom hact hmul] H) (y : Σ s, Fin (R.slots s)) :
    (SymPlGH.Record.Direct.listHom hact hmul x y).1 ∈ Φ ↔ y.1 ∈ Φ :=
  twSlotList_mem_iff τ x.left x.right (hτ x.right) y

/-- **The lists of the semidirect product read on the frame of `Φ`** (Section 14): a pair `(g, t)` acts as its stored
list `α_g A_t` read on the frame. -/
def listFrameHom : R.Perms ⋊[SymPlGH.Record.Direct.actHom hact hmul] H →* Equiv.Perm (R.sortFrame hq Φ).Slot :=
  (R.sortFrameListHom hq Φ).comp ((SymPlGH.Record.Direct.listHom hact hmul).codRestrict (R.keepSorts Φ)
    fun x => (R.mem_keepSorts Φ).mpr (listHom_mem_iff Φ τ hτ hact hmul x))

/-- **The frame list of the value of a group word in the semidirect product is the value of the word at the frame
lists of the leaves** (Section 14). -/
theorem frameList_listHom_pairValue (words : List SymPlGH.Record.Direct.GroupWordNode) (leaf : ℕ → R.Perms × H) (i : ℕ)
    (hP : ∀ z, (SymPlGH.Record.Direct.listHom hact hmul (SymPlGH.Record.Direct.pairValue hact hmul words leaf i)
      z).1 ∈ Φ ↔ z.1 ∈ Φ) :
    R.sortFrameList hq Φ (SymPlGH.Record.Direct.listHom hact hmul
        (SymPlGH.Record.Direct.pairValue hact hmul words leaf i)) hP =
      SymPlGH.Record.Direct.groupWordValue words (fun j => frameListOf hq Φ τ hτ (leaf j).1 (leaf j).2) i :=
  SymPlGH.Record.Direct.map_groupWordValue (listFrameHom hq Φ τ hτ hact hmul) words _ i

/-- **The frame list of the stored list of the identity at the twist `1` is the identity.** -/
theorem frameListOf_one (hmul : ∀ t u, τ (t * u) = τ t * τ u) : frameListOf hq Φ τ hτ 1 1 = 1 := by
  have e : twSlotList τ (1 : R.Perms) (1 : H) = 1 := by rw [twSlotList_one, twist_one_of_mul τ hmul]
  calc frameListOf hq Φ τ hτ 1 1 = R.sortFrameListHom hq Φ 1 := R.sortFrameList_congr hq Φ e _ _
    _ = 1 := map_one _

end Frames

/-! ## The keys of the visits commute with the operation -/

section Visits

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (hq : R.slotWidth ≤ q) (Φ : Finset R.sorts)
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) (hτ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (R.sortFrame hq Φ) op)
  {N : ℕ} (D : (Fin N → Fin q) → Prop)

variable (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv)
  (HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  (v₀ : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)

/-- **The node of every visit expands** when the node of the root visit does. -/
theorem rowVisits_expands (X : CompressedExpansion S) (wx : WordProgram)
    {v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v)
    (h₀ : ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X wx v₀.node = some (E, ps)) :
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X wx v.node = some (E, ps) := by
  induction hv with
  | root => exact h₀
  | @compL v f g _ hn _ ih =>
      obtain ⟨E, ps, h⟩ := ih
      rw [hn] at h
      obtain ⟨Ef, pf, -, -, hf, -, -⟩ := EvenProg.expandVars_comp_some h
      exact ⟨Ef, pf, hf⟩
  | @compR v f g _ hn _ ih =>
      obtain ⟨E, ps, h⟩ := ih
      rw [hn] at h
      obtain ⟨-, -, Eg, pg, -, hg, -⟩ := EvenProg.expandVars_comp_some h
      exact ⟨Eg, pg, hg⟩
  | @tensorL v f g _ hn ih =>
      obtain ⟨E, ps, h⟩ := ih
      rw [hn] at h
      obtain ⟨Ef, pf, -, -, hf, -⟩ := EvenProg.expandVars_tensor_some h
      exact ⟨Ef, pf, hf⟩
  | @tensorR v f g _ hn ih =>
      obtain ⟨E, ps, h⟩ := ih
      rw [hn] at h
      obtain ⟨-, -, Eg, pg, -, hg⟩ := EvenProg.expandVars_tensor_some h
      exact ⟨Eg, pg, hg⟩

end Visits

end SymPlGH.Evaluation.Odd.Record
