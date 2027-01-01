module

public import SymPlGH.Paper.OrderEightFamily.DiagonalEnum
public import SymPlGH.Paper.OrderEightFamily.DiagonalGroups

/-!
# The check over a core, in natural-number arithmetic

The same tests as `diagCheck`, with the exponents computed as natural numbers and reduced
modulo four only when a power of `i` is added: `diagCheckN` equals `diagCheck` when the natural
core exponents reduce to the core exponents (`diagCheckN_eq`). This is the form that is
evaluated.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.OrderEight

/-- Adding `i ^ e`, for a natural exponent `e`. -/
def addPowN (e : ℕ) (z : GaussianInt) : GaussianInt :=
  match e % 4 with
  | 0 => ⟨z.re + 1, z.im⟩
  | 1 => ⟨z.re, z.im + 1⟩
  | 2 => ⟨z.re - 1, z.im⟩
  | _ => ⟨z.re, z.im - 1⟩

/-- The sum of `i ^ e` over a list of natural exponents. -/
def usN : List ℕ → GaussianInt
  | [] => 0
  | e :: l => addPowN e (usN l)

theorem addPowN_eq (e : ℕ) (z : GaussianInt) : addPowN e z = addPow (e : ZMod 4) z := by
  have h := Nat.mod_lt e (show 0 < 4 by norm_num)
  have hc : ((e : ℕ) : ZMod 4) = ((e % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod e 4).symm
  unfold addPowN
  rw [hc]
  generalize e % 4 = r at h ⊢
  interval_cases r <;> rfl

/-- A natural exponent as an optional exponent modulo four. -/
def optCast (e : ℕ) : Option (ZMod 4) := some (e : ZMod 4)

theorem usN_eq : ∀ l : List ℕ, usN l = usumO (l.map optCast)
  | [] => rfl
  | e :: l => by simp only [usN, List.map_cons, optCast, usumO, usN_eq l, addPowN_eq]

variable {n : ℕ}

/-- F3 in natural exponents. -/
def pathN (Kn : Fin n → Fin n → ℕ) (sN : Fin n → ℕ) (x y : Fin n) : GaussianInt :=
  usN (List.ofFn fun z => 2 * sN z + Kn x z + Kn y z)

/-- F1 in natural exponents. -/
def pendantN (Kn : Fin n → Fin n → ℕ) (dN : Fin n → ℕ) (x : Fin n) : GaussianInt :=
  usN (List.ofFn fun z => dN x + dN z + Kn x z)

/-- F2 in natural exponents. -/
def pendantLoopN (Kn : Fin n → Fin n → ℕ) (dN : Fin n → ℕ) (x : Fin n) : GaussianInt :=
  usN (List.ofFn fun z => dN x + dN z + Kn x z + (dN z + dN z + Kn z z))

def passSigmaN (Kn : Fin n → Fin n → ℕ) (sN : Fin n → ℕ) : Bool :=
  listTorsion (valuesList2 (pathN Kn sN))

def passDeltaN (Kn : Fin n → Fin n → ℕ) (dN : Fin n → ℕ) : Bool :=
  listTorsion (valuesList (pendantN Kn dN)) && listTorsion (valuesList (pendantLoopN Kn dN))

/-- Natural core exponents read modulo four. -/
def castK (Kn : Fin n → Fin n → ℕ) (x y : Fin n) : ZMod 4 := (Kn x y : ZMod 4)

/-- The check at one bit vector `s`. -/
def diagBody [NeZero n] (Kn : Fin n → Fin n → ℕ)
    (gt : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool) (W : List (Witness n))
    (s : Fin n → ZMod 2) : Bool :=
  decide (s 0 ≠ 0) || !passSigmaN Kn (fun x => (s x).val) ||
    allVec n fun t => decide (t 0 ≠ 0) || !passDeltaN Kn (fun x => (s x).val + 2 * (t x).val) ||
      verdict (castK Kn) (gt s t) W (deltaOf s t)

/-- **The check over a core, in natural-number arithmetic.** -/
def diagCheckN [NeZero n] (Kn : Fin n → Fin n → ℕ)
    (gt : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool) (W : List (Witness n)) : Bool :=
  allVec n (diagBody Kn gt W)

theorem allVec_cons {k : ℕ} {P : (Fin (k + 1) → ZMod 2) → Bool}
    (h0 : (allVec k fun v => P (Fin.cons 0 v)) = true)
    (h1 : (allVec k fun v => P (Fin.cons 1 v)) = true) : allVec (k + 1) P = true := by
  simp only [allVec, h0, h1, Bool.and_self]

theorem usN_ofFn {k : ℕ} (f : Fin k → ℕ) :
    usN (List.ofFn f) = usumO (List.ofFn fun z => some (f z : ZMod 4)) := by
  rw [usN_eq, List.map_ofFn]; rfl

theorem diagCheckN_eq [NeZero n] (Kn : Fin n → Fin n → ℕ)
    (gt : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Bool)
    (W : List (Witness n)) : diagCheckN Kn gt W = diagCheck (castK Kn) gt W := by
  set Kx := castK Kn
  have hK : ∀ x y, ((Kn x y : ℕ) : ZMod 4) = Kx x y := fun _ _ => rfl
  have hp : ∀ s : Fin n → ZMod 2, pathN Kn (fun x => (s x).val) = pathS Kx (fun x => 2 * lift (s x)) := by
    intro s; funext x y
    simp only [pathN, pathS, usN_ofFn]
    congr 1; congr 1; funext z; congr 1
    push_cast [hK]; rfl
  have hd : ∀ s t : Fin n → ZMod 2, passDeltaN Kn (fun x => (s x).val + 2 * (t x).val) =
      passDelta Kx (deltaOf s t) := by
    intro s t
    have e1 : pendantN Kn (fun x => (s x).val + 2 * (t x).val) = pendantE Kx (deltaOf s t) := by
      funext x
      simp only [pendantN, pendantE, usN_ofFn]
      congr 1; congr 1; funext z; congr 1
      push_cast [hK]; simp only [dkdExponent, deltaOf, lift]
    have e2 : pendantLoopN Kn (fun x => (s x).val + 2 * (t x).val) =
        pendantLoopE Kx (deltaOf s t) := by
      funext x
      simp only [pendantLoopN, pendantLoopE, usN_ofFn]
      congr 1; congr 1; funext z; congr 1
      push_cast [hK]; simp only [dkdExponent, deltaOf, lift]
    simp only [passDeltaN, passDelta, e1, e2]
  unfold diagCheckN diagCheck
  congr 1; funext s
  simp only [diagBody, passSigmaN, passSigma, hp, hd]
  rfl

/-! ### The core exponents as natural numbers -/

/-- The bit `j` of `u`. -/
def bitN (u j : ℕ) : ℕ := (u >>> j) &&& 1

/-- `xᵀ b y` for `b = (b₀₀, b₀₁, b₀₂, b₁₁, b₁₂, b₂₂)` on the classes `x mod m`, `y mod m`, as a
natural number. -/
def coreN (b₀₀ b₀₁ b₀₂ b₁₁ b₁₂ b₂₂ m : ℕ) (x y : Fin n) : ℕ :=
  let u := x.val % m
  let v := y.val % m
  b₀₀ * (bitN u 0 * bitN v 0) + b₀₁ * (bitN u 0 * bitN v 1 + bitN u 1 * bitN v 0) +
    b₀₂ * (bitN u 0 * bitN v 2 + bitN u 2 * bitN v 0) + b₁₁ * (bitN u 1 * bitN v 1) +
    b₁₂ * (bitN u 1 * bitN v 2 + bitN u 2 * bitN v 1) + b₂₂ * (bitN u 2 * bitN v 2)

/-! ### The core `J` -/

theorem qMarkTest_unique {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Subsingleton Γ]
    (m : Γ → GaussianInt) : QMarkTest m := by
  by_cases h : m 0 = 0
  · left; intro g; rwa [Subsingleton.elim g 0]
  · right
    have hm : ∀ g, m g = m 0 := fun g => by rw [Subsingleton.elim g 0]
    refine ⟨0, h, fun _ _ _ _ => by rw [hm]; exact h, fun _ _ => by rw [hm]; exact h,
      fun _ _ => by rw [hm, hm 0], fun _ _ _ _ _ _ => by simp only [hm]⟩

theorem coreKx_J (n : ℕ) (x y : Fin n) : coreKx [0, 0, 0, 0, 0, 0] 1 n x y = 0 := by
  simp [coreKx, coreBilinear, Nat.mod_one, bit]

/-- **The core `J`**: every `D J D` is of group type. -/
theorem isOfGroupType_J {n : ℕ} [NeZero n] (δ : Fin n → ZMod 4) :
    IsOfGroupType (ofExponents (dkdExponent (coreKx [0, 0, 0, 0, 0, 0] 1 n) δ)) := by
  have := isOfGroupType_of_test (Γ := ZMod 1) (fun _ => 0) (fun g => ⟨0, Subsingleton.elim _ _⟩)
    (fun _ _ => 0) (fun _ _ _ => by simp) (fun _ _ => rfl) (by decide) δ
    (fun k _ => qMarkTest_unique _)
  have he : dkdExponent (coreKx [0, 0, 0, 0, 0, 0] 1 n) δ = fun x y => δ x + δ y + 0 := by
    funext x y; simp [dkdExponent, coreKx_J]
  rwa [he]

end SymPlGH.Paper.OrderEightFamily
