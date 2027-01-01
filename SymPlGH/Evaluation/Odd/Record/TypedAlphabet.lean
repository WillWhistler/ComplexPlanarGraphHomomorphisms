module

public import SymPlGH.Even.Direct.VariantFamily
public import SymPlGH.Even.Direct.Even.EvenRouteNames
public import SymPlGH.Even.Direct.TwistedCoupons

@[expose] public section

attribute [local simp] Function.swap

/-!
# The typed alphabet of the labelled frame and its carriers in global coordinates

Lemmas 14.24 and 14.32 (the code passages and readers of the letters),
read in the labelled frame of Section 14: copies `D_v` of the class code, one
for each label `v`, all with the class code's points and crossings, and the two pointed codes.

The local family is a family `F₀` of the three entrance codes pulled back along `LocalCode.forget`
(`CodeFamily.comap`): a variant `v` has the points and the crossings of the class code. A permutation `λ` of
the labels relabels the local codes (`LocalCode.relabel`), fixing the pointed codes.

In global coordinates (Section 14) a letter at the lift `λ` passes the code of global sort `c` by the
passage of the local code `λ c` (`globalCarrier`): on a variant `v` by the untyped passage at `λ v`, on a
pointed code by the untyped passage. Its reader by the global sort `c` is the untyped reader by the local code
`λ c` (`globalReader`). Since the crossings of the local family do not depend on the labels, these are again a
carrier and a reader of the local family.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition

/-- **A code family pulled back along a function of the index types**: the code `t` has the points and
the crossings of the code `f t`. -/
def CodeFamily.comap {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (F : CodeFamily σ) (f : τ → σ) : CodeFamily τ where
  X t := F.X (f t)
  fintype t := F.fintype (f t)
  decEq t := F.decEq (f t)
  cross s t := F.cross (f s) (f t)
  unitary s t := F.unitary (f s) (f t)
  magic s t := F.magic (f s) (f t)
  unitFlip s t := F.unitFlip (f s) (f t)
  opposite s t := F.opposite (f s) (f t)
  braid s t u := F.braid (f s) (f t) (f u)
  fixesCopy s := F.fixesCopy (f s)

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open scoped Matrix

variable {R : Type}

/-- **The relabelling of the local codes** by a permutation of the labels (Section 14): a variant `v`
goes to `λ v`, the pointed codes are fixed. -/
def LocalCode.relabel (l : Equiv.Perm R) : LocalCode R → LocalCode R
  | .inl v => .inl (l v)
  | .inr b => .inr b

/-- Relabelling a value code applies the permutation. -/
@[simp] theorem LocalCode.relabel_inl (l : Equiv.Perm R) (v : R) :
    LocalCode.relabel l (.inl v) = .inl (l v) := rfl

/-- Relabelling a shore code leaves it unchanged. -/
@[simp] theorem LocalCode.relabel_inr (l : Equiv.Perm R) (b : Bool) :
    LocalCode.relabel l (.inr b) = .inr b := rfl

/-- Relabelling by the identity is the identity. -/
@[simp] theorem LocalCode.relabel_one (c : LocalCode R) : LocalCode.relabel 1 c = c := by
  cases c <;> rfl

/-- Relabelling by a product is relabelling twice. -/
theorem LocalCode.relabel_mul (l m : Equiv.Perm R) (c : LocalCode R) :
    LocalCode.relabel (l * m) c = LocalCode.relabel l (LocalCode.relabel m c) := by
  cases c <;> rfl

/-- Relabelling by the inverse undoes relabelling. -/
@[simp] theorem LocalCode.relabel_inv_relabel (l : Equiv.Perm R) (c : LocalCode R) :
    LocalCode.relabel l⁻¹ (LocalCode.relabel l c) = c := by
  cases c <;> simp

/-- Relabelling undoes relabelling by the inverse. -/
@[simp] theorem LocalCode.relabel_relabel_inv (l : Equiv.Perm R) (c : LocalCode R) :
    LocalCode.relabel l (LocalCode.relabel l⁻¹ c) = c := by
  cases c <;> simp

/-- The physical code is unchanged by a relabelling. -/
@[simp] theorem LocalCode.forget_relabel (l : Equiv.Perm R) (c : LocalCode R) :
    LocalCode.forget (LocalCode.relabel l c) = LocalCode.forget c := by
  cases c <;> rfl

variable [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode)

/-- **The local family** (for Lemma 14.32): the entrance codes pulled back to the local codes, one copy
of the class code for every label. -/
abbrev localFamily : CodeFamily (LocalCode R) := F₀.comap LocalCode.forget

variable {F₀} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The carrier of a letter at a lift in global coordinates** (Section 14; the letters `(x, λ)`): the code
of global sort `c` passes by the untyped passage of the local code `λ c`. -/
def globalCarrier (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) :
    (localFamily (R := R) F₀).Carrier Y where
  pass c := match c with
    | .inl v => h.pass (.inl (l v))
    | .inr b => h.pass (.inr b)
  unitary c := match c with
    | .inl v => h.unitary (.inl (l v))
    | .inr b => h.unitary (.inr b)
  magic c := match c with
    | .inl v => h.magic (.inl (l v))
    | .inr b => h.magic (.inr b)
  braid c c' := match c, c' with
    | .inl v, .inl w => h.braid (.inl (l v)) (.inl (l w))
    | .inl v, .inr b => h.braid (.inl (l v)) (.inr b)
    | .inr b, .inl w => h.braid (.inr b) (.inl (l w))
    | .inr b, .inr b' => h.braid (.inr b) (.inr b')

/-- The global carrier passes a value code as the local carrier passes the relabelled value. -/
@[simp] theorem globalCarrier_pass_inl (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) (v : R) :
    (globalCarrier h l).pass (.inl v) = h.pass (.inl (l v)) := rfl

/-- The global carrier passes a shore code as the local carrier does. -/
@[simp] theorem globalCarrier_pass_inr (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) (b : Bool) :
    (globalCarrier h l).pass (.inr b) = h.pass (.inr b) := rfl

/-- Two carriers with the same passages are equal. -/
theorem carrier_ext {F : CodeFamily (LocalCode R)} {P Q : F.Carrier Y} (h : ∀ c, P.pass c = Q.pass c) :
    P = Q := by
  cases P
  cases Q
  congr
  funext c
  exact h c

/-- **The reader of a letter at a lift in global coordinates** (Section 14: the reading leg of a carry read
at type `λ` by the local code `r` has the global sort `λ⁻¹ r`): the untyped reader by a variant, read by a
variant of global sort `w` (in the typed alphabet `w = l⁻¹ v`). The points and crossings of a variant do not
depend on its label, so the projections and their naturality are those of the untyped reader. -/
def globalReaderInl {h : (localFamily (R := R) F₀).Carrier Y} {v : R}
    (r : (localFamily (R := R) F₀).Reader h (.inl v)) (l : Equiv.Perm R) (w : R) :
    (localFamily (R := R) F₀).Reader (globalCarrier h l) (.inl w) where
  proj := r.proj
  herm := r.herm
  orth := r.orth
  sum := r.sum
  natural t a c x := match t with
    | .inl w => r.natural (.inl (l w)) a c x
    | .inr b => r.natural (.inr b) a c x

/-- **The reader of a letter by a pointed code at a lift**: the untyped reader by the same pointed code. -/
def globalReaderInr {h : (localFamily (R := R) F₀).Carrier Y} {b : Bool}
    (r : (localFamily (R := R) F₀).Reader h (.inr b)) (l : Equiv.Perm R) :
    (localFamily (R := R) F₀).Reader (globalCarrier h l) (.inr b) where
  proj := r.proj
  herm := r.herm
  orth := r.orth
  sum := r.sum
  natural t a c x := match t with
    | .inl w => r.natural (.inl (l w)) a c x
    | .inr b' => r.natural (.inr b') a c x

/-- The passage at the global sort `l⁻¹ v` of the carrier at the lift `l` is the untyped passage at `v`. -/
theorem globalCarrier_pass_inv (h : (localFamily (R := R) F₀).Carrier Y) (l : Equiv.Perm R) (v : R) :
    (globalCarrier h l).pass (.inl (l⁻¹ v)) = h.pass (.inl v) := by
  show h.pass (.inl (l (l⁻¹ v))) = h.pass (.inl v)
  rw [show l (l⁻¹ v) = v from Equiv.apply_symm_apply l v]

/-- The passage at the global sort `l⁻¹ v` of the carrier at the lift `σ * l` is the untyped passage at
`σ v`. -/
theorem globalCarrier_pass_mul_inv (h : (localFamily (R := R) F₀).Carrier Y) (σ l : Equiv.Perm R) (v : R) :
    (globalCarrier h (σ * l)).pass (.inl (l⁻¹ v)) = h.pass (.inl (σ v)) := by
  show h.pass (.inl ((σ * l) (l⁻¹ v))) = h.pass (.inl (σ v))
  rw [Equiv.Perm.mul_apply, show l (l⁻¹ v) = v from Equiv.apply_symm_apply l v]

variable (F₀) in
/-- The points of a local code read as the points of its relabelled code (the copies share their points). -/
def relabelPoint (l : Equiv.Perm R) : ∀ s : LocalCode R,
    (localFamily (R := R) F₀).X s → (localFamily (R := R) F₀).X (LocalCode.relabel l s)
  | .inl _ => id
  | .inr _ => id

variable (F₀) in
/-- The points of a relabelled local code read as the points of the code. -/
def relabelPointBack (l : Equiv.Perm R) : ∀ s : LocalCode R,
    (localFamily (R := R) F₀).X (LocalCode.relabel l s) → (localFamily (R := R) F₀).X s
  | .inl _ => id
  | .inr _ => id

variable (F₀) in
/-- **The two orientations of a name of the labelled frame, in local coordinates** (for Lemma 14.32): carriers of the
local family on `Fin n` for the letter `x` (`false`) and its genuine dual
(`true`); the dual carries the label-shifted mates, `(h^{x∨}_{σ r})_{ij} = ((h^x_r)_{ji})ᵀ` with `σ = s(x)`;
natural readers by the local code `s₀` on `x` and by `σ s₀` on the dual (Section 14: a carry read on the
left by `v_a` is read on the right by `v_b = σ v_a`); the letter facts on the orientations read as lines; and the
cup laws of the two orientations, the points of the two reading copies identified. -/
structure LabelledName (n : ℕ) (σ : Equiv.Perm R) (s₀ : LocalCode R) where
  carrier : Bool → (localFamily (R := R) F₀).Carrier (Fin n)
  mate_inl : ∀ (v : R) (j l : F₀.X .classCode), passageBlock ((carrier true).pass (.inl (σ v))) j l =
    (passageBlock ((carrier false).pass (.inl v)) l j)ᵀ
  mate_inr : ∀ (b : Bool) (j l : F₀.X (LocalCode.forget (.inr b : LocalCode R))),
    passageBlock ((carrier true).pass (.inr b)) j l = (passageBlock ((carrier false).pass (.inr b)) l j)ᵀ
  reader : (localFamily (R := R) F₀).Reader (carrier false) s₀
  readerDual : (localFamily (R := R) F₀).Reader (carrier true) (LocalCode.relabel σ s₀)
  isLine : Bool → Prop
  facts : isLine false → ReaderLineFacts (carrier false) s₀ reader
  factsDual : isLine true → ReaderLineFacts (carrier true) (LocalCode.relabel σ s₀) readerDual
  cupLaw : CupLawRaw reader.proj (passageBlock ((carrier false).pass s₀))
    (fun y => readerDual.proj (relabelPoint F₀ σ s₀ y))
  cupLawDual : CupLawRaw readerDual.proj (passageBlock ((carrier true).pass (LocalCode.relabel σ s₀)))
    (fun y => reader.proj (relabelPointBack F₀ σ s₀ y))

variable {n : ℕ} {σ : Equiv.Perm R}

/-- **The typed name at a lift, read by a variant** (for Lemma 14.32): the letter `x` at the lift `l`
and its dual at `σ * l` in global coordinates, both read by the global sort `l⁻¹ v`. -/
def LabelledName.typedInl {v : R} (N : LabelledName F₀ n σ (.inl v)) (l : Equiv.Perm R) :
    NameCarriers (localFamily (R := R) F₀) n where
  carrier o := match o with
    | true => globalCarrier (N.carrier true) (σ * l)
    | false => globalCarrier (N.carrier false) l
  mate c j l' := match c, j, l' with
    | .inl w, j, l' => N.mate_inl (l w) j l'
    | .inr b, j, l' => N.mate_inr b j l'
  sort _ := .inl (l⁻¹ v)
  reader o := match o with
    | true => globalReaderInl N.readerDual (σ * l) (l⁻¹ v)
    | false => globalReaderInl N.reader l (l⁻¹ v)
  isLine := N.isLine
  facts o := match o with
    | true => fun h => by
        unfold ReaderLineFacts
        rw [globalCarrier_pass_mul_inv]
        exact N.factsDual h
    | false => fun h => by
        unfold ReaderLineFacts
        rw [globalCarrier_pass_inv]
        exact N.facts h
  sameSort := rfl
  cupLaw o := match o with
    | true => by
        simp only [cast_eq]
        rw [globalCarrier_pass_mul_inv]
        exact N.cupLawDual
    | false => by
        simp only [cast_eq]
        rw [globalCarrier_pass_inv]
        exact N.cupLaw

/-- **The typed name at a lift, read by a pointed code** (Section 14: a current is read by the pointed
code of its shore at every lift). -/
def LabelledName.typedInr {b : Bool} (N : LabelledName F₀ n σ (.inr b)) (l : Equiv.Perm R) :
    NameCarriers (localFamily (R := R) F₀) n where
  carrier o := match o with
    | true => globalCarrier (N.carrier true) (σ * l)
    | false => globalCarrier (N.carrier false) l
  mate c j l' := match c, j, l' with
    | .inl w, j, l' => N.mate_inl (l w) j l'
    | .inr b, j, l' => N.mate_inr b j l'
  sort _ := .inr b
  reader o := match o with
    | true => globalReaderInr N.readerDual (σ * l)
    | false => globalReaderInr N.reader l
  isLine := N.isLine
  facts o := match o with
    | true => fun h => N.factsDual h
    | false => fun h => N.facts h
  sameSort := rfl
  cupLaw o := match o with
    | true => by
        simp only [cast_eq]
        exact N.cupLawDual
    | false => by
        simp only [cast_eq]
        exact N.cupLaw

/-- **The typed name at a lift** (for Lemma 14.32). -/
def LabelledName.typed : ∀ {s₀ : LocalCode R}, LabelledName F₀ n σ s₀ → Equiv.Perm R →
    NameCarriers (localFamily (R := R) F₀) n
  | .inl _, N, l => N.typedInl l
  | .inr _, N, l => N.typedInr l

/-- **The carriers of a typed name** are the global carriers of the untyped orientations, the forward one at
the lift `l`, the dual one at `σ * l`. -/
theorem LabelledName.typed_carrier : ∀ {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀) (l : Equiv.Perm R)
    (o : Bool), (N.typed l).carrier o = globalCarrier (N.carrier o) (if o then σ * l else l)
  | .inl _, _, _, true => rfl
  | .inl _, _, _, false => rfl
  | .inr _, _, _, true => rfl
  | .inr _, _, _, false => rfl

/-- The passages of a typed name are algebraic when those of the untyped orientations are. -/
theorem LabelledName.typed_carrier_algebraic {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀)
    (alg : ∀ o s u v, IsAlgebraic ℚ ((N.carrier o).pass s u v)) (l : Equiv.Perm R) (o : Bool)
    (s : LocalCode R) (u v) : IsAlgebraic ℚ (((N.typed l).carrier o).pass s u v) := by
  rw [N.typed_carrier l o]
  cases s with
  | inl w => exact alg o (.inl ((if o then σ * l else l) w)) u v
  | inr b => exact alg o (.inr b) u v

/-- The readers of a typed name are algebraic when those of the untyped orientations are. -/
theorem LabelledName.typed_reader_algebraic : ∀ {s₀ : LocalCode R} (N : LabelledName F₀ n σ s₀)
    (_ : ∀ x u v, IsAlgebraic ℚ (N.reader.proj x u v)) (_ : ∀ x u v, IsAlgebraic ℚ (N.readerDual.proj x u v))
    (l : Equiv.Perm R) (o : Bool) (x u v), IsAlgebraic ℚ (((N.typed l).reader o).proj x u v)
  | .inl _, _, alg, _, _, false, x, u, v => alg x u v
  | .inl _, _, _, algD, _, true, x, u, v => algD x u v
  | .inr _, _, alg, _, _, false, x, u, v => alg x u v
  | .inr _, _, _, algD, _, true, x, u, v => algD x u v

/-! ## The typed names and letters -/

section TypedNames

variable (R)

/-- **The number of a lift**: its position in a fixed enumeration of the permutations of the labels. -/
def typedLiftIndex (l : Equiv.Perm R) : ℕ := (Fintype.equivFin (Equiv.Perm R) l).val

/-- **The lift with a given number** (the identity off the enumeration). -/
def typedLift (k : ℕ) : Equiv.Perm R :=
  if h : k < Fintype.card (Equiv.Perm R) then (Fintype.equivFin (Equiv.Perm R)).symm ⟨k, h⟩ else 1

/-- The lift at the lift index of `l` is `l`. -/
theorem typedLift_typedLiftIndex (l : Equiv.Perm R) : typedLift R (typedLiftIndex R l) = l := by
  simp [typedLift, typedLiftIndex]

/-- **The typed name** of the name `n` whose forward orientation has the left lift `l` (Section 14: the
letters of the datum are the pairs `(x, λ)`). -/
def typedName (n : ℕ) (l : Equiv.Perm R) : ℕ := Nat.pair n (typedLiftIndex R l)

/-- The first component of a typed name is the name. -/
@[simp] theorem typedName_name (n : ℕ) (l : Equiv.Perm R) : (Nat.unpair (typedName R n l)).1 = n := by
  simp [typedName, Nat.unpair_pair]

/-- The lift of a typed name is its permutation. -/
@[simp] theorem typedName_lift (n : ℕ) (l : Equiv.Perm R) :
    typedLift R (Nat.unpair (typedName R n l)).2 = l := by
  simp [typedName, Nat.unpair_pair, typedLift_typedLiftIndex]

/-- Typed names are injective in the name and the permutation. -/
theorem typedName_injective {n n' : ℕ} {l l' : Equiv.Perm R} (h : typedName R n l = typedName R n' l') :
    n = n' ∧ l = l' := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun c => (Nat.unpair c).1) h
  · simpa using congrArg (fun c => typedLift R (Nat.unpair c).2) h

/-- **The typed names**: every name at every lift of its forward orientation. -/
def typedNames (names : List ℕ) : List ℕ :=
  names.flatMap fun n => (Finset.univ : Finset (Equiv.Perm R)).toList.map (typedName R n)

/-- A code is a typed name exactly when it types some listed name by some permutation. -/
theorem mem_typedNames {names : List ℕ} {c : ℕ} :
    c ∈ typedNames R names ↔ ∃ n ∈ names, ∃ l, c = typedName R n l := by
  unfold typedNames
  constructor
  · intro h
    obtain ⟨n, hn, hc⟩ := List.mem_flatMap.mp h
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hc
    exact ⟨n, hn, l, rfl⟩
  · rintro ⟨n, hn, l, rfl⟩
    exact List.mem_flatMap.mpr ⟨n, hn, List.mem_map.mpr ⟨l, Finset.mem_toList.mpr (Finset.mem_univ l), rfl⟩⟩

/-- Typing a listed name gives a typed name. -/
theorem typedName_mem {names : List ℕ} {n : ℕ} (hn : n ∈ names) (l : Equiv.Perm R) :
    typedName R n l ∈ typedNames R names :=
  (mem_typedNames R).mpr ⟨n, hn, l, rfl⟩

/-- The name of a typed name is listed. -/
theorem name_mem_of_mem_typedNames {names : List ℕ} {c : ℕ} (hc : c ∈ typedNames R names) :
    (Nat.unpair c).1 ∈ names := by
  obtain ⟨n, hn, l, rfl⟩ := (mem_typedNames R).mp hc
  simpa using hn

/-- A nonempty list of names gives a nonempty list of typed names. -/
theorem typedNames_pos {names : List ℕ} (h : 0 < names.length) : 0 < (typedNames R names).length := by
  obtain ⟨n, hn⟩ : ∃ n, n ∈ names := ⟨names[0], List.getElem_mem h⟩
  exact List.length_pos_of_mem (typedName_mem R hn 1)

/-- **The dimension of a typed name**: that of its name. -/
def typedDimOf (dimOf : ℕ → ℕ) (c : ℕ) : ℕ := dimOf (Nat.unpair c).1

/-- The dimension of a typed name is the dimension of the name. -/
@[simp] theorem typedDimOf_typedName (dimOf : ℕ → ℕ) (n : ℕ) (l : Equiv.Perm R) :
    typedDimOf dimOf (typedName R n l) = dimOf n := by
  simp [typedDimOf]

variable {R}

/-- **The typed letter** of the letter `x` at the left lift `μ`: its name typed by the left lift of the forward
orientation, `μ` itself for `x` and `s x * μ` for a dual letter (the dual starts where the forward orientation
ends, Lemma 13.25). -/
def typedLetter (s : Letter → Equiv.Perm R) (x : Letter) (μ : Equiv.Perm R) : Letter :=
  (typedName R x.1 (if x.2 then s x * μ else μ), x.2)

/-- **The typed word** of the word `w` starting at the left lift `μ`: every letter at its own left lift. -/
def typedWord (s : Letter → Equiv.Perm R) : Word → Equiv.Perm R → Word
  | [], _ => []
  | x :: w, μ => typedLetter s x μ :: typedWord s w (s x * μ)

/-- The typed word has the length of the word. -/
theorem length_typedWord (s : Letter → Equiv.Perm R) (w : Word) (μ : Equiv.Perm R) :
    (typedWord s w μ).length = w.length := by
  induction w generalizing μ with
  | nil => rfl
  | cons x w ih => simp [typedWord, ih]

/-- **The dual of a typed letter is the typed dual letter at the lift after the letter** (Section 14: the dual
of `(x, λ)` is `(x^∨, σ_x λ)`). -/
theorem dualLetter_typedLetter (s : Letter → Equiv.Perm R) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (x : Letter) (μ : Equiv.Perm R) :
    dualLetter (typedLetter s x μ) = typedLetter s (dualLetter x) (s x * μ) := by
  obtain ⟨n, o⟩ := x
  cases o
  · have hm : s (n, true) = (s (n, false))⁻¹ := mate (n, false)
    simp [typedLetter, dualLetter, hm]
  · simp [typedLetter, dualLetter]

end TypedNames

/-! ## The even datum of the typed names -/

variable {names : List ℕ} {dimOf : ℕ → ℕ} (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R)
  (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))

/-- **The carriers of the typed names** (for Lemma 14.32): the typed name of `n` at the lift `l` carries
the typed orientations of `n` at `l`. -/
def typedNameCarriers (i : Fin (typedNames R names).length) :
    NameCarriers (localFamily (R := R) F₀) (typedDimOf dimOf (typedNames R names)[i]) :=
  (N (Nat.unpair (typedNames R names)[i]).1 (name_mem_of_mem_typedNames R (List.getElem_mem _))).typed
    (typedLift R (Nat.unpair (typedNames R names)[i]).2)

/-- **The even record datum of the typed names** (Section 14: the letters of the datum are the typed letters
`(x, λ)`, and `(x, λ)` passes the code of global sort `c` by the passage of the local code `λ c`;
Lemmas 14.24 and 14.32): `EvenDatumCore.ofNames` at the typed names with their carriers and readers,
on a frame of the local
family. -/
def typedDatum {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
    (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
    (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
    (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
    (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
    (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
    (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
    (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
    (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
    (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (A : RangeActuals Rs) :
    EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf) :=
  EvenDatumCore.ofNames (typedNames_pos R names_pos) (localFamily (R := R) F₀) sort Rs full cross_algebraic
    ι_algebraic (typedNameCarriers σ' s₀ N)
    (fun _ o s u v => (N _ _).typed_carrier_algebraic (carrier_algebraic _ _) _ o s u v)
    (fun _ o x u v => (N _ _).typed_reader_algebraic (reader_algebraic _ _) (readerDual_algebraic _ _) _ o x u v)
    coupons couponWords couponTable table_algebraic A

end SymPlGH.Record.Direct
