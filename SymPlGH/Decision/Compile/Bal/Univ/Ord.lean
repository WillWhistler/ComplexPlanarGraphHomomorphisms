module

public import SymPlGH.Decision.Compile.Bal.Listed
public import SymPlGH.Decision.Compile.Symbolic
public import SymPlGH.Decision.Compile.Flat

/-!
# Ordinary values of diagram expressions

Lemma 43.1, the joint calculation: each generator is read at the tuple entry of its
specified type, with ordinary cups, flips and adjoints. The symmetric letters are `D` (letter
number `0`, `true`) and `D̄` (letter number `1`, `false`); a generator list names, for each
generator, its words (as word tokens) and its type: `0` a given map, `1`, `2` the cups
`D D̄`, `D̄ D`, `3`, `4` the caps `D̄ D → 1`, `D D̄ → 1`, and any other type a flip of two letters.

The ordinary value of a diagram expression (`ovG`) in dimension `n` is computed on flat matrices
with entries in any commutative ring with a conjugation: the given maps are read from a family
`T`, the cups, caps and flips are the ordinary ones (`gcup`, `gcap`, `gflip`), composition is the
product, the tensor product the Kronecker product, the adjoint the conjugate transpose, and the
coherence maps identities. A ring homomorphism compatible with the conjugations carries values
to values (`ovG_map`). The symbolic value (`sov`) with entries complex polynomials in real
coordinates evaluates to the complex value (`eval_sov`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.Univ

open Finset SymPlGH.Decision.Spaces SymPlGH.Decision.Compile SymPlGH.Decision.Run

/-! ### Flat matrices over a ring -/

section Ring

variable {R : Type*} [CommRing R]

/-- The product of flat matrices of sizes `r × n` and `n × c`. -/
def gmul (r n c : ℕ) (A B : ℕ → ℕ → R) : ℕ → ℕ → R := fun i j =>
  if i < r ∧ j < c then ∑ k ∈ range n, A i k * B k j else 0

/-- The Kronecker product of flat matrices of sizes `r₁ × c₁` and `r₂ × c₂`. -/
def gkron (r₁ c₁ r₂ c₂ : ℕ) (A B : ℕ → ℕ → R) : ℕ → ℕ → R := fun i j =>
  if i < r₁ * r₂ ∧ j < c₁ * c₂ then A (i / r₂) (j / c₂) * B (i % r₂) (j % c₂) else 0

/-- The identity of size `n`. -/
def gid (n : ℕ) : ℕ → ℕ → R := fun i j => if i = j ∧ i < n then 1 else 0

/-- The conjugate transpose of a flat matrix of size `r × c`. -/
def gadj (cj : R → R) (r c : ℕ) (A : ℕ → ℕ → R) : ℕ → ℕ → R := fun i j =>
  if i < c ∧ j < r then cj (A j i) else 0

/-- The ordinary cup `∑ eₓ ⊗ eₓ` on `n` coordinates. -/
def gcup (n : ℕ) : ℕ → ℕ → R := fun i j =>
  if j = 0 ∧ i < n * n ∧ i / n = i % n then 1 else 0

/-- The ordinary cap. -/
def gcap (n : ℕ) : ℕ → ℕ → R := fun i j =>
  if i = 0 ∧ j < n * n ∧ j / n = j % n then 1 else 0

/-- The flip of two letters on `n` coordinates each. -/
def gflip (n : ℕ) : ℕ → ℕ → R := fun i j =>
  if i < n * n ∧ j < n * n ∧ i / n = j % n ∧ i % n = j / n then 1 else 0

end Ring

/-! ### Words and generators -/

/-- The symmetric letter of a letter number: `0` is `D`, `1` is `D̄`. -/
def lb : ℕ → Option Bool
  | 0 => some true
  | 1 => some false
  | _ => none

/-- The word in `D, D̄` of a word in letter numbers; other letters are read as the empty word. -/
def wB (W : Word ℕ) : Word Bool := wdec lb W

/-- The number of ordinary coordinates of a word in dimension `n`. -/
abbrev sz (n : ℕ) (W : Word Bool) : ℕ := wsize (fun _ => n) W

/-- Generator lists: source tokens, target tokens and type. -/
abbrev GenL := List (List ℕ × List ℕ × ℕ)

/-- The words of the generator `k`. -/
def gsrc (gs : GenL) (k : ℕ) : Word Bool := wB (decW (gs.getD k ([], [], 0)).1)
/-- The target word of the `k`-th generator. -/
def gtgt (gs : GenL) (k : ℕ) : Word Bool := wB (decW (gs.getD k ([], [], 0)).2.1)
/-- The type of the generator `k`. -/
def gkind (gs : GenL) (k : ℕ) : ℕ := (gs.getD k ([], [], 0)).2.2

section Ring

variable {R : Type*} [CommRing R]

/-- The ordinary value of a generator: the given matrix for type `0`, otherwise the ordinary
cup, cap or flip. -/
def gval (n : ℕ) (T : ℕ → ℕ → ℕ → R) (kd k : ℕ) : ℕ → ℕ → R :=
  match kd with
  | 0 => T k
  | 1 => gcup n
  | 2 => gcup n
  | 3 => gcap n
  | 4 => gcap n
  | _ => gflip n

variable (cj : R → R) (n : ℕ) (gs : GenL) (V : ℕ → ℕ → ℕ → R)

/-- **The value of a diagram expression** on `n` coordinates per letter, the generator `k` read
as `V k`, when it is well typed. -/
def ovG : UTm → Option (Word Bool × Word Bool × (ℕ → ℕ → R))
  | .id W => some (wB W, wB W, gid (sz n (wB W)))
  | .comp f g => match ovG f, ovG g with
    | some (U, V, F), some (V', W, G) =>
      if V = V' then some (U, W, gmul (sz n W) (sz n V) (sz n U) G F) else none
    | _, _ => none
  | .tensor f g => match ovG f, ovG g with
    | some (U, V, F), some (U', V', G) =>
      some (.tensor U U', .tensor V V', gkron (sz n V) (sz n U) (sz n V') (sz n U') F G)
    | _, _ => none
  | .adj f => (ovG f).map fun r => (r.2.1, r.1, gadj cj (sz n r.2.1) (sz n r.1) r.2.2)
  | .assoc U V W => some (.tensor (.tensor (wB U) (wB V)) (wB W),
      .tensor (wB U) (.tensor (wB V) (wB W)), gid (sz n (wB U) * (sz n (wB V) * sz n (wB W))))
  | .assocI U V W => some (.tensor (wB U) (.tensor (wB V) (wB W)),
      .tensor (.tensor (wB U) (wB V)) (wB W), gid (sz n (wB U) * (sz n (wB V) * sz n (wB W))))
  | .lu U => some (.tensor .empty (wB U), wB U, gid (sz n (wB U)))
  | .luI U => some (wB U, .tensor .empty (wB U), gid (sz n (wB U)))
  | .ru U => some (.tensor (wB U) .empty, wB U, gid (sz n (wB U)))
  | .ruI U => some (wB U, .tensor (wB U) .empty, gid (sz n (wB U)))
  | .gen k => if k < gs.length then some (gsrc gs k, gtgt gs k, V k) else none

end Ring

/-! ### Change of ring -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Entrywise image of a flat matrix. -/
def gmap (A : ℕ → ℕ → R) : ℕ → ℕ → S := fun i j => φ (A i j)

/-- Mapping entries commutes with generic products. -/
theorem gmap_gmul (r n c : ℕ) (A B : ℕ → ℕ → R) :
    gmap φ (gmul r n c A B) = gmul r n c (gmap φ A) (gmap φ B) := by
  funext i j; simp only [gmap, gmul]; split_ifs <;> simp

/-- Mapping entries commutes with generic Kronecker products. -/
theorem gmap_gkron (r₁ c₁ r₂ c₂ : ℕ) (A B : ℕ → ℕ → R) :
    gmap φ (gkron r₁ c₁ r₂ c₂ A B) = gkron r₁ c₁ r₂ c₂ (gmap φ A) (gmap φ B) := by
  funext i j; simp only [gmap, gkron]; split_ifs <;> simp

/-- Mapping entries preserves the generic identity. -/
theorem gmap_gid (n : ℕ) : gmap φ (gid n : ℕ → ℕ → R) = gid n := by
  funext i j; simp only [gmap, gid]; split_ifs <;> simp

/-- Mapping entries commutes with generic adjoints when it commutes with the conjugations. -/
theorem gmap_gadj {cj : R → R} {cj' : S → S} (hcj : ∀ a, φ (cj a) = cj' (φ a)) (r c : ℕ)
    (A : ℕ → ℕ → R) : gmap φ (gadj cj r c A) = gadj cj' r c (gmap φ A) := by
  funext i j; simp only [gmap, gadj]; split_ifs <;> simp [hcj]

/-- Mapping entries preserves the generic cup. -/
theorem gmap_gcup (n : ℕ) : gmap φ (gcup n : ℕ → ℕ → R) = gcup n := by
  funext i j; simp only [gmap, gcup]; split_ifs <;> simp

/-- Mapping entries preserves the generic cap. -/
theorem gmap_gcap (n : ℕ) : gmap φ (gcap n : ℕ → ℕ → R) = gcap n := by
  funext i j; simp only [gmap, gcap]; split_ifs <;> simp

/-- Mapping entries preserves the generic flip. -/
theorem gmap_gflip (n : ℕ) : gmap φ (gflip n : ℕ → ℕ → R) = gflip n := by
  funext i j; simp only [gmap, gflip]; split_ifs <;> simp

/-- Applying a ring map to the generator values is taking the generator values of the mapped
    tables. -/
theorem gmap_gval (n : ℕ) (T : ℕ → ℕ → ℕ → R) (kd k : ℕ) :
    gmap φ (gval n T kd k) = gval n (fun k => gmap φ (T k)) kd k := by
  match kd with
  | 0 => rfl
  | 1 => exact gmap_gcup φ n
  | 2 => exact gmap_gcup φ n
  | 3 => exact gmap_gcap φ n
  | 4 => exact gmap_gcap φ n
  | _ + 5 => exact gmap_gflip φ n

/-- The image of a typed value. -/
def omap : Option (Word Bool × Word Bool × (ℕ → ℕ → R)) → Option (Word Bool × Word Bool × (ℕ → ℕ → S)) :=
  Option.map fun r => (r.1, r.2.1, gmap φ r.2.2)

/-- **Values commute with a change of ring** compatible with the conjugations. -/
theorem ovG_map {cj : R → R} {cj' : S → S} (hcj : ∀ a, φ (cj a) = cj' (φ a)) (n : ℕ) (gs : GenL)
    (T : ℕ → ℕ → ℕ → R) : ∀ t : UTm,
    ovG cj' n gs (fun k => gmap φ (T k)) t = omap φ (ovG cj n gs T t)
  | .id W => by simp [ovG, omap, gmap_gid]
  | .comp f g => by
    have hf := ovG_map hcj n gs T f
    have hg := ovG_map hcj n gs T g
    simp only [ovG, hf, hg]
    rcases ovG cj n gs T f with _ | ⟨U, V, F⟩ <;> rcases ovG cj n gs T g with _ | ⟨V', W, G⟩ <;>
      simp only [omap, Option.map_none, Option.map_some]
    split_ifs <;> simp [gmap_gmul]
  | .tensor f g => by
    have hf := ovG_map hcj n gs T f
    have hg := ovG_map hcj n gs T g
    simp only [ovG, hf, hg]
    rcases ovG cj n gs T f with _ | ⟨U, V, F⟩ <;> rcases ovG cj n gs T g with _ | ⟨V', W, G⟩ <;>
      simp [omap, gmap_gkron]
  | .adj f => by
    have hf := ovG_map hcj n gs T f
    simp only [ovG, hf]
    rcases ovG cj n gs T f with _ | ⟨U, V, F⟩ <;> simp [omap, gmap_gadj φ hcj]
  | .assoc U V W => by simp [ovG, omap, gmap_gid]
  | .assocI U V W => by simp [ovG, omap, gmap_gid]
  | .lu U => by simp [ovG, omap, gmap_gid]
  | .luI U => by simp [ovG, omap, gmap_gid]
  | .ru U => by simp [ovG, omap, gmap_gid]
  | .ruI U => by simp [ovG, omap, gmap_gid]
  | .gen k => by
    simp only [ovG]
    split_ifs <;> simp [omap]

end Map

/-! ### Complex and symbolic values -/

/-- The complex ordinary value, with the complex conjugation. -/
abbrev ov (n : ℕ) (gs : GenL) (T : ℕ → FM) : UTm → Option (Word Bool × Word Bool × FM) :=
  ovG (star : ℂ → ℂ) n gs T

/-- The generic product of complex flat matrices is the flat product. -/
theorem gmul_eq_fmul (r n c : ℕ) (A B : FM) : gmul r n c A B = fmul r n c A B := rfl
/-- The generic Kronecker product of complex flat matrices is the flat one. -/
theorem gkron_eq_fkron (r₁ c₁ r₂ c₂ : ℕ) (A B : FM) :
    gkron r₁ c₁ r₂ c₂ A B = fkron r₁ c₁ r₂ c₂ A B := rfl
/-- The generic identity is the flat identity. -/
theorem gid_eq_fid (n : ℕ) : (gid n : FM) = fid n := rfl

/-- Symbolic ordinary cup, cap and flip. -/
def scup (n : ℕ) : SM := tab (n * n) 1 fun i j => if j = 0 ∧ i / n = i % n then CP.int 1 else CP.int 0
/-- The symbolic `1 × n²` cap matrix, with entry `1` at the diagonal pairs. -/
def scap (n : ℕ) : SM := tab 1 (n * n) fun i j => if i = 0 ∧ j / n = j % n then CP.int 1 else CP.int 0
/-- The symbolic `n² × n²` flip matrix exchanging the two tensor factors. -/
def sflip (n : ℕ) : SM :=
  tab (n * n) (n * n) fun i j => if i / n = j % n ∧ i % n = j / n then CP.int 1 else CP.int 0

/-- The symbolic value of a generator. -/
def sgval (n : ℕ) (TS : ℕ → SM) (kd k : ℕ) : SM :=
  match kd with
  | 0 => TS k
  | 1 => scup n
  | 2 => scup n
  | 3 => scap n
  | 4 => scap n
  | _ => sflip n

variable (n : ℕ) (gs : GenL) (VS : ℕ → SM)

/-- **The symbolic ordinary value** of a diagram expression. -/
def sov : UTm → Option (Word Bool × Word Bool × SM)
  | .id W => some (wB W, wB W, idS (sz n (wB W)))
  | .comp f g => match sov f, sov g with
    | some (U, V, F), some (V', W, G) =>
      if V = V' then some (U, W, mulS (sz n W) (sz n V) (sz n U) G F) else none
    | _, _ => none
  | .tensor f g => match sov f, sov g with
    | some (U, V, F), some (U', V', G) =>
      some (.tensor U U', .tensor V V', kronS (sz n V) (sz n U) (sz n V') (sz n U') F G)
    | _, _ => none
  | .adj f => (sov f).map fun r => (r.2.1, r.1, adjS (sz n r.2.1) (sz n r.1) r.2.2)
  | .assoc U V W => some (.tensor (.tensor (wB U) (wB V)) (wB W),
      .tensor (wB U) (.tensor (wB V) (wB W)), idS (sz n (wB U) * (sz n (wB V) * sz n (wB W))))
  | .assocI U V W => some (.tensor (wB U) (.tensor (wB V) (wB W)),
      .tensor (.tensor (wB U) (wB V)) (wB W), idS (sz n (wB U) * (sz n (wB V) * sz n (wB W))))
  | .lu U => some (.tensor .empty (wB U), wB U, idS (sz n (wB U)))
  | .luI U => some (wB U, .tensor .empty (wB U), idS (sz n (wB U)))
  | .ru U => some (.tensor (wB U) .empty, wB U, idS (sz n (wB U)))
  | .ruI U => some (wB U, .tensor (wB U) .empty, idS (sz n (wB U)))
  | .gen k => if k < gs.length then some (gsrc gs k, gtgt gs k, VS k) else none

/-- Evaluation of a typed symbolic value. -/
def oeval (y : ℕ → ℝ) : Option (Word Bool × Word Bool × SM) → Option (Word Bool × Word Bool × FM) :=
  Option.map fun r => (r.1, r.2.1, SM.eval y r.2.2)

/-- The symbolic cup evaluates to the generic cup. -/
theorem eval_scup (y : ℕ → ℝ) : SM.eval y (scup n) = gcup n := by
  rw [scup, eval_tab]; funext i j; simp only [gcup]
  by_cases h1 : j = 0 <;> by_cases h2 : i < n * n <;> by_cases h3 : i / n = i % n <;>
    simp [fbox, h1, h2, h3, CP.eval_int]

/-- The symbolic cap evaluates to the generic cap. -/
theorem eval_scap (y : ℕ → ℝ) : SM.eval y (scap n) = gcap n := by
  rw [scap, eval_tab]; funext i j; simp only [gcap]
  by_cases h1 : i = 0 <;> by_cases h2 : j < n * n <;> by_cases h3 : j / n = j % n <;>
    simp [fbox, h1, h2, h3, CP.eval_int]

/-- The symbolic flip evaluates to the generic flip. -/
theorem eval_sflip (y : ℕ → ℝ) : SM.eval y (sflip n) = gflip n := by
  rw [sflip, eval_tab]; funext i j; simp only [gflip]
  by_cases h1 : i < n * n <;> by_cases h2 : j < n * n <;>
    by_cases h3 : i / n = j % n ∧ i % n = j / n <;> simp [fbox, h1, h2, h3, CP.eval_int]

/-- The symbolic generator values evaluate to the generator values of the evaluated tables. -/
theorem eval_sgval (y : ℕ → ℝ) (kd k : ℕ) :
    SM.eval y (sgval n VS kd k) = gval n (fun k => SM.eval y (VS k)) kd k := by
  match kd with
  | 0 => rfl
  | 1 => exact eval_scup n y
  | 2 => exact eval_scup n y
  | 3 => exact eval_scap n y
  | 4 => exact eval_scap n y
  | _ + 5 => exact eval_sflip n y

/-- **Symbolic values evaluate to complex values.** -/
theorem eval_sov (y : ℕ → ℝ) : ∀ t : UTm,
    oeval y (sov n gs VS t) = ov n gs (fun k => SM.eval y (VS k)) t
  | .id W => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .comp f g => by
    have hf := eval_sov y f
    have hg := eval_sov y g
    simp only [ovG, ← hf, ← hg]
    simp only [sov]
    rcases sov n gs VS f with _ | ⟨U, V, F⟩ <;> rcases sov n gs VS g with _ | ⟨V', W, G⟩ <;>
      simp only [oeval, Option.map_none, Option.map_some]
    split_ifs <;> simp [eval_mulS, gmul_eq_fmul]
  | .tensor f g => by
    have hf := eval_sov y f
    have hg := eval_sov y g
    simp only [ovG, ← hf, ← hg]
    simp only [sov]
    rcases sov n gs VS f with _ | ⟨U, V, F⟩ <;> rcases sov n gs VS g with _ | ⟨V', W, G⟩ <;>
      simp [oeval, eval_kronS, gkron_eq_fkron]
  | .adj f => by
    have hf := eval_sov y f
    simp only [ovG, ← hf]
    simp only [sov]
    rcases sov n gs VS f with _ | ⟨U, V, F⟩
    · simp [oeval]
    · simp [oeval, eval_adjS]; rfl
  | .assoc U V W => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .assocI U V W => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .lu U => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .luI U => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .ru U => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .ruI U => by simp [sov, ovG, oeval, eval_idS, gid_eq_fid]
  | .gen k => by
    simp only [sov, ovG]
    split_ifs <;> simp [oeval]

end SymPlGH.Decision.Compile.Bal.Univ
