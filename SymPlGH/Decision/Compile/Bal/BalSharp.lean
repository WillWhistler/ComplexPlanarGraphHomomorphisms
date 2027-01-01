module

public import SymPlGH.Decision.Compile.Bal.Skel
public import SymPlGH.Decision.Compile.Bal.BalModel
public import SymPlGH.Decision.Compile.Bal.WordRelabel
public import SymPlGH.Decision.Compile.Bal.RNest
public import SymPlGH.Decision.Spaces.Pair.RelabelChecks
public import SymPlGH.Decision.Spaces.Pair.SharpChecks
public import SymPlGH.Decision.Spaces.Pair.ListGens
public import SymPlGH.Decision.Spaces.Sharp.Bend
public import SymPlGH.Decision.Spaces.Sharp.Data

/-!
# The shape of sharp data read in the balanced word category

Section 43 and Theorem 45.2. Sharp data in a category `C` with letters
`D : Bool → C` and remainders `R : κ → C`, read by a strict word functor `Φ` into the balanced word
category of bimodules `A₀` over a reference (the letter `l` read as the word of the bimodule
`lcode e l`), give a shape (`balSkel`). The functor is a relabelling functor onto the letters of the
shape (`balΨ`); the shape lists, slot by slot, the flat readings of the images of the swaps, the
passages, the maps `b`, the decomposition blocks, the symmetric generators and the generators of the
whole category, and the flat actions of the basis of the reference on every letter code. Symmetric
letters have codes `0, 1`; the remainder `l` has code `2 + e l` for an enumeration
`e : κ ≃ Fin n`; the letter sizes are `dims`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile

universe u v

/-- A symmetric letter as an index below `2`. -/
def bfin (a : Bool) : Fin 2 := ⟨a.toNat, Bool.toNat_lt a⟩

/-- The symmetric letters as indices below `2`. -/
def boolFin : Bool ≃ Fin 2 where
  toFun := bfin
  invFun i := decide (i.val = 1)
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The letter code of a letter: symmetric letters `0, 1`, remainders from `2`. -/
def lcode {κ : Type} {n : ℕ} (e : κ ≃ Fin n) : Bool ⊕ κ → ℕ
  | .inl a => a.toNat
  | .inr l => 2 + (e l).val

/-- The flat codes of the leaves of a word: `0` an empty leaf, `lcode e l + 1` the letter `l`. -/
def gcodes {κ : Type} {n : ℕ} (e : κ ≃ Fin n) (X : Word (Bool ⊕ κ)) : List ℕ :=
  (leaves X).map fun o => o.elim 0 fun l => lcode e l + 1

/-- The code of a remainder index (`0` for `R₀`). -/
def rcode {κ : Type} {n : ℕ} (e : κ ≃ Fin n) : Option κ → ℕ
  | none => 0
  | some l => (e l).val + 1

/-- The code of an index below `n` or none. -/
def fcode {n : ℕ} (i : Option (Fin n)) : ℕ := i.elim 0 fun m => m.val + 1

/-- The code of an optional index below `n` is at most `n`. -/
theorem fcode_le {n : ℕ} (i : Option (Fin n)) : fcode i ≤ n := by
  cases i with
  | none => exact Nat.zero_le _
  | some m => simp only [fcode, Option.elim]; have := m.isLt; omega

/-- The index of a code. -/
def fdec (n c : ℕ) : Option (Fin n) := if h : c ≠ 0 ∧ c - 1 < n then some ⟨c - 1, h.2⟩ else none

/-- Decoding the code of an optional index gives it back. -/
theorem fdec_fcode {n : ℕ} (i : Option (Fin n)) : fdec n (fcode i) = i := by
  cases i with
  | none => rfl
  | some m =>
    unfold fdec
    split_ifs with h
    · simp [fcode]
    · exact absurd ⟨by simp [fcode], by simp [fcode]⟩ h

/-- An enumeration of a finite type. -/
def enumOf (α : Type) [h : Finite α] : List α :=
  (@Finset.univ α (Fintype.ofFinite α)).toList

/-- Every element of a finite type lies in its enumeration. -/
theorem mem_enumOf {α : Type} [Finite α] (x : α) : x ∈ enumOf α := by
  simp [enumOf]

/-- The remainder indices, `R₀` first. -/
def remIdx {κ : Type} {n : ℕ} (e : κ ≃ Fin n) : List (Option κ) :=
  none :: (List.finRange n).map (some ∘ e.symm)

/-- Every optional remainder index lies in the list `remIdx e`. -/
theorem mem_remIdx {κ : Type} {n : ℕ} (e : κ ≃ Fin n) (i : Option κ) : i ∈ remIdx e := by
  cases i with
  | none => exact List.mem_cons_self
  | some l => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨e l, List.mem_finRange _, by simp⟩)

section Letters

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)

/-- **The letters read in the balanced word category**: the letter `l` is the word of the bimodule
`lcode e l`. -/
def balW {κ : Type} {n : ℕ} (e : κ ≃ Fin n) (l : Bool ⊕ κ) : BalObj A₀ := ⟨.letter (lcode e l)⟩

/-- The symmetric letters of the shape. -/
def shD (a : Fin 2) : BalObj A₀ := ⟨leafW (a.val + 1)⟩

/-- The remainders of the shape. -/
def shR {n : ℕ} (l : Fin n) : BalObj A₀ := ⟨leafW (2 + l.val + 1)⟩

/-- Realizing a word in the balanced letters is realizing the renamed word in the letters of the
    sharp data. -/
theorem real_balW {κ : Type} {n : ℕ} (e : κ ≃ Fin n) :
    ∀ X : Word (Bool ⊕ κ), real (balW A₀ e) X = real (gl (shR A₀) (shD A₀)) (wmap (Sum.map boolFin e) X)
  | .empty => rfl
  | .letter (.inl a) => by cases a <;> rfl
  | .letter (.inr _) => rfl
  | .tensor X Y => congrArg₂ (· ⊗ ·) (real_balW e X) (real_balW e Y)

/-- The letter data of the bimodules `A₀` with the sizes `dims`. -/
def balData (dims : List ℕ) (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0) : BalData where
  K := K
  F := F
  A := A₀
  dim g := dims.getD g 0
  enum g := Fintype.equivFinOfCardEq (hcard g)

end Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))

/-- **The reading of `Φ` on the letters of the shape.** -/
abbrev balΨ : RelabelFunctor d (BalObj.monoidalDagger A₀) (gl R D)
    (gl (shR A₀ (n := dims.length - 2)) (shD A₀)) (Sum.map boolFin e) :=
  RelabelFunctor.ofWord Φ (real_balW A₀ e)

variable {A₀} in
/-- The slot of a map of the balanced word category. -/
def slotOf {X Y : BalObj A₀} (f : X ⟶ Y) : Slot :=
  (szL (balData A₀ dims hcard).dimU (wflatU Y.word), szL (balData A₀ dims hcard).dimU (wflatU X.word),
    (balData A₀ dims hcard).flatCat.read f)

/-- **The listed data of sharp data read in the balanced word category.** -/
def balSkel : Skel where
  dims := dims
  nsym := 2
  kdim := F.k
  cst := consts.mapIdx fun n c =>
    ((slotOf dims hcard (Φ.map c.2.2)).1, (slotOf dims hcard (Φ.map c.2.2)).2.1, lit n,
      (slotOf dims hcard (Φ.map c.2.2)).2.2)
  sw := (List.finRange 2).map fun a => (List.finRange 2).map fun b =>
    slotOf dims hcard (((centralPassages R Z).mapR (balΨ dims e A₀ Φ)).swap a b)
  rp := (List.finRange 2).map fun a => (List.finRange (dims.length - 2)).map fun l =>
    slotOf dims hcard (((centralPassages R Z).mapR (balΨ dims e A₀ Φ)).remPass a l)
  bm := (remIdx e).flatMap fun i => (remIdx e).flatMap fun j =>
    (@enumOf (bs.idx i j) (hbs i j)).map fun x =>
      (rcode e i, rcode e j, encW (wmap Bool.toNat (bs.word x)),
        slotOf dims hcard ((balΨ dims e A₀ Φ).bmapR rfl rfl (bs.map x)))
  eb := (List.range (dims.length - 1)).map fun c => (List.finRange (dims.length - 2)).map fun l =>
    ((E.mapR (balΨ dims e A₀ Φ)).blocks (fdec (dims.length - 2) c) l).map
      fun x => (fcode x.1, encW (wN x.2.1), slotOf dims hcard x.2.2)
  sy := sg.map fun g => (encW (wmap Bool.toNat g.1), encW (wmap Bool.toNat g.2.1),
    slotOf dims hcard ((balΨ dims e A₀ Φ).symR (U := g.1) (V := g.2.1) rfl rfl g.2.2))
  cg := G.map fun g => (gcodes e g.1, gcodes e g.2.1,
    slotOf dims hcard ((balΨ dims e A₀ Φ).map (X := nest g.1) (Y := nest g.2.1)
      ((toNest (gl R D) g.1).inv ≫ g.2.2 ≫ (toNest (gl R D) g.2.1).hom)))
  al := (List.range (dims.length + 1)).map fun c => (List.range F.k).map fun i =>
    ((balData A₀ dims hcard).dimU c, (balData A₀ dims hcard).dimU c, (balData A₀ dims hcard).fL [c] i)
  ar := (List.range (dims.length + 1)).map fun c => (List.range F.k).map fun i =>
    ((balData A₀ dims hcard).dimU c, (balData A₀ dims hcard).dimU c, (balData A₀ dims hcard).fR [c] i)
  extra := extra

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The natural number of a Boolean is below `2`. -/
alias toNat_lt := Bool.toNat_lt

/-- The symmetric word of the tokens of a word in `Bool`. -/
theorem canonS_toNat (U : Word Bool) :
    (SK).shape.canonS (encW (wmap Bool.toNat U)) = wmap boolFin U := by
  rw [Shape.canonS, decW_encW]
  induction U with
  | empty => rfl
  | letter a =>
    show ((SK).shape.decS a.toNat).elim _ _ = _
    rw [Shape.decS, dite_of (show a.toNat < (SK).shape.nsym from toNat_lt a)]
    rfl
  | tensor U V hU hV => exact congrArg₂ Word.tensor hU hV

/-- Decoding the shifted letter code of a letter returns that letter. -/
theorem decG0_lcode (l : Bool ⊕ κ) :
    (SK).shape.decG0 (lcode e l + 1) = some (Sum.map boolFin e l) := by
  rw [Shape.decG0, ite_of_not (Nat.succ_ne_zero _), Nat.add_sub_cancel]
  cases l with
  | inl a =>
    rw [Shape.decG, dite_of (show lcode e (.inl a) < (SK).shape.nsym from toNat_lt a)]
    rfl
  | inr l =>
    have h1 : ¬ (lcode e (.inr l) < (SK).shape.nsym) := by
      show ¬ (2 + (e l).val < 2); omega
    have h2 : lcode e (.inr l) - (SK).shape.nsym < (SK).shape.nrem := by
      show 2 + (e l).val - 2 < dims.length - 2; have := (e l).isLt; omega
    rw [Shape.decG, dite_of_not h1, dite_of h2]
    show some (Sum.inr ⟨2 + (e l).val - 2, h2⟩) = some (Sum.inr (e l))
    congr 2
    exact Fin.ext (by simp)

/-- The general word of the flat codes of a word is its right-nested relabelled word. -/
theorem canonG_gcodes (X : Word (Bool ⊕ κ)) :
    (SK).shape.canonG (gcodes e X) = wmap (Sum.map boolFin e) (nest X) := by
  rw [Shape.canonG, gcodes, List.map_map, nest, rnest_map]
  congr 1
  refine List.map_congr_left fun o _ => ?_
  cases o with
  | none => rfl
  | some l => exact decG0_lcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra l

/-- The code of a remainder index of the shape, renamed along `e`, is its code `rcode e`. -/
theorem ocode_map (i₀ : Option κ) : (SK).shape.ocode (i₀.map e) = rcode e i₀ := by
  cases i₀ <;> rfl

/-- The code of a remainder of the shape is its code as an optional index. -/
theorem ocode_eq_fcode (i : Option (SK).shape.Rem) : (SK).shape.ocode i = fcode i := by
  cases i <;> rfl

/-- Decoding the code of a remainder of the shape gives it back. -/
theorem odec_fcode (i : Option (SK).shape.Rem) : (SK).shape.odec (fcode i) = i := by
  cases i with
  | none => rfl
  | some m =>
    have hm : fcode (some m) - 1 < (SK).shape.nrem := by simp [fcode]
    unfold Shape.odec
    split_ifs with h0 <;> simp_all [fcode]

/-- The coding of the remainders of the shape is injective. -/
theorem ocode_injective {i j : Option (SK).shape.Rem} (h : (SK).shape.ocode i = (SK).shape.ocode j) :
    i = j := by
  rw [← odec_fcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra i,
    ← odec_fcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra j, ← ocode_eq_fcode, ← ocode_eq_fcode, h]

end SymPlGH.Decision.Compile.Bal
