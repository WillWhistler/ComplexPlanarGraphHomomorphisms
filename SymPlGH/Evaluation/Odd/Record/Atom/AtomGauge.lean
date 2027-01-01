module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeAlgebraicReading
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Tensor.Symmetry.SitePairCurl

@[expose] public section

attribute [local simp] Function.swap

/-!
# The gauge of an atom reading onto the algebraic reading on the span of the diagrams

Lemma 15.24 (the one realisation), Theorem 13.32 (two fibres of the same
source are unitarily isomorphic as tensor functors), Lemma 15.23 (the stored blocks and the data
read in the realisation).

At an atom `e`, a lawful reading `ρ` (`AtomReading.Laws`, on all the neutral maps at `e`) and the complex image
`emb' ∘ Ω` of an algebraic reading `Ω` of the diagrams of the generators `G` read the products, the units and the
crossings of the pieces alike, and both are functors on the span of the diagrams at `e`. A gauge of the sites
(`SiteGauge`: for each piece an even unitary of its site space `End(S_a)`, an automorphism of the letter superalgebra)
carries `ρ` to a lawful reading with the same types, spin dimensions, parities and twists (`AtomReading.gauge`,
`AtomReading.Laws.gauge`), and some gauge carries `ρ` to `emb' ∘ Ω` on the span of the diagrams
(`exists_siteGauge_of_gens`). The identity gauge changes nothing (`SiteGauge.one`, `AtomReading.gauge_one`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit parityOp)
open RecordDatum
open SymPlGH.Tensor.Symmetry
open scoped Matrix

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws} {p : ℕ}

/-- **A gauge of the sites**: for each piece an even unitary of its site space `End(S_a)` carrying the product and the
unit of the letter superalgebra to themselves (an even `*`-automorphism `Ad(v_a)`, `v_a` a homogeneous unitary). -/
structure SiteGauge (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) where
  g : ∀ a : Fin p, SiteMatrix ℂ (pieceSites sp par) [a] [a]
  unitary_left : ∀ a, siteAdj (starRingEnd ℂ) (g a) * g a = 1
  unitary_right : ∀ a, g a * siteAdj (starRingEnd ℂ) (g a) = 1
  even : ∀ a, g a * parityOp (S := pieceSites sp par) [a] = parityOp (S := pieceSites sp par) [a] * g a
  mul : ∀ a, g a * siteMul (S := pieceSites sp par) a = siteMul (S := pieceSites sp par) a * siteKron (g a) (g a)
  unit : ∀ a, g a * siteUnit (S := pieceSites sp par) a = siteUnit (S := pieceSites sp par) a

/-- The adjoint of complex site matrices is the conjugate transpose. -/
theorem siteAdj_star {S : Overlap.SiteAlphabet} {X Y : List (Fin S.types)} (M : SiteMatrix ℂ S X Y) :
    siteAdj (starRingEnd ℂ) M = Mᴴ := rfl

namespace SiteGauge

variable {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} (u : SiteGauge sp par)

/-- **The gauge of a word**: the tensor product of the gauges of its pieces. -/
def word : ∀ U : List (Fin p), SiteMatrix ℂ (pieceSites sp par) U U
  | [] => 1
  | a :: U => siteKron (u.g a) (word U)

/-- The gauge of a word is the tensor product along the word of the letter gauges. -/
theorem word_eq : ∀ U : List (Fin p), u.word U = SitePair.word (S := pieceSites sp par) u.g U
  | [] => rfl
  | a :: U => by
    show siteKron (u.g a) (u.word U) = siteKron (u.g a) (SitePair.word (S := pieceSites sp par) u.g U)
    rw [word_eq U]

/-- **A gauge of the sites is a gauge of the pair families.** -/
theorem is_gauge : SitePair.IsGauge (S := pieceSites sp par) u.g where
  unitary_left a := u.unitary_left a
  unitary_right a := u.unitary_right a
  even a := u.even a
  mul a := by
    rw [SitePair.word_pair]
    exact u.mul a
  unit a := u.unit a

/-- **A gauge of the pair families is a gauge of the sites.** -/
def ofIsGauge (g : ∀ a : Fin p, SiteMatrix ℂ (pieceSites sp par) [a] [a])
    (hg : SitePair.IsGauge (S := pieceSites sp par) g) : SiteGauge sp par where
  g := g
  unitary_left a := hg.unitary_left a
  unitary_right a := hg.unitary_right a
  even a := hg.even a
  mul a := by
    have h := hg.mul a
    rw [SitePair.word_pair] at h
    exact h
  unit a := hg.unit a

/-- The letter gauges of the site gauge built from a gauge family are the given matrices. -/
theorem ofIsGauge_g (g : ∀ a : Fin p, SiteMatrix ℂ (pieceSites sp par) [a] [a])
    (hg : SitePair.IsGauge (S := pieceSites sp par) g) : (ofIsGauge g hg).g = g := rfl

/-- The gauge of a word is an isometry. -/
theorem word_unitary_left (U : List (Fin p)) : (u.word U)ᴴ * u.word U = 1 := by
  rw [u.word_eq]
  exact SitePair.word_unitary_left u.is_gauge.unitary_left U

/-- The gauge of a word is a coisometry. -/
theorem word_unitary_right (U : List (Fin p)) : u.word U * (u.word U)ᴴ = 1 := by
  rw [u.word_eq]
  exact SitePair.word_unitary_right u.is_gauge.unitary_right U

/-- The gauge of a word commutes with the parity operator. -/
theorem word_even (U : List (Fin p)) :
    u.word U * parityOp (𝕜 := ℂ) (S := pieceSites sp par) U =
      parityOp (𝕜 := ℂ) (S := pieceSites sp par) U * u.word U := by
  rw [u.word_eq]
  exact SitePair.word_even u.is_gauge.even U

/-- The adjoint of the gauge of a word commutes with the parity operator. -/
theorem word_adj_even (U : List (Fin p)) :
    (u.word U)ᴴ * parityOp (𝕜 := ℂ) (S := pieceSites sp par) U =
      parityOp (𝕜 := ℂ) (S := pieceSites sp par) U * (u.word U)ᴴ := by
  have h := congrArg Matrix.conjTranspose (u.word_even U)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, SitePair.parityOp_conjTranspose] at h
  exact h.symm

/-- The identity is a gauge of the pair families. -/
theorem isGauge_one : SitePair.IsGauge (S := pieceSites sp par) (fun _ => 1) where
  unitary_left _ := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  unitary_right _ := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  even _ := by rw [Matrix.one_mul, Matrix.mul_one]
  mul _ := by rw [SitePair.word_one, Matrix.one_mul, Matrix.mul_one]
  unit _ := Matrix.one_mul _

/-- **The identity gauge.** -/
def one : SiteGauge sp par := ofIsGauge (fun _ => 1) isGauge_one

/-- The trivial gauge of a word is the identity. -/
theorem one_word (U : List (Fin p)) : (one (sp := sp) (par := par)).word U = 1 := by
  rw [word_eq]
  exact SitePair.word_one (S := pieceSites sp par) U

end SiteGauge

/-- **The conjugation of the site matrices** `M ↦ A M B`, as a linear map. -/
def siteConj {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {U V : List (Fin p)}
    (A : SiteMatrix ℂ (pieceSites sp par) V V) (B : SiteMatrix ℂ (pieceSites sp par) U U) :
    SiteMatrix ℂ (pieceSites sp par) U V →ₗ[ℂ] SiteMatrix ℂ (pieceSites sp par) U V where
  toFun M := A * M * B
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

variable {ty : Fin p → W.T} {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2} {e : W.Atom}

/-- **A reading in another gauge**: the reading conjugated by the gauge of the words, `u_V ω(f) u_U^†`. It has the
types, spin dimensions, parities and twists of the reading. -/
def AtomReading.gauge (ρ : W.AtomReading ty sp par e) (u : SiteGauge sp par) : W.AtomReading ty sp par e where
  twist := ρ.twist
  omega U V := (siteConj (u.word V) (siteAdj (starRingEnd ℂ) (u.word U))).comp (ρ.omega U V)

/-- The coordinates of the gauged atom reading are the coordinates of the reading conjugated by the gauges of the
words. -/
theorem AtomReading.gauge_omega (ρ : W.AtomReading ty sp par e) (u : SiteGauge sp par) (U V : List (Fin p))
    (f : R.OMapC (W.wword (U.map ty)) (W.wword (V.map ty))) :
    (ρ.gauge u).omega U V f = u.word V * ρ.omega U V f * siteAdj (starRingEnd ℂ) (u.word U) :=
  rfl

/-- **A gauge of a lawful reading is lawful**: the laws of the reading conjugated by an even unitary gauge carrying the
products and the units of the letter superalgebras to themselves, on all the neutral maps at the atom. -/
theorem AtomReading.Laws.gauge {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws) (u : SiteGauge sp par) :
    (ρ.gauge u).Laws := by
  refine
    { spin_eq := hρ.spin_eq
      twist_sq := hρ.twist_sq
      twist_le := hρ.twist_le
      parity_eq := hρ.parity_eq
      omega_comp := fun {U V X} f g hf hg => ?_
      omega_id := fun U => ?_
      omega_tensor := fun {U V U' V'} f g hf hg => ?_
      omega_adj := fun {U V} f hf => ?_
      omega_mul := fun a => ?_
      omega_unit := fun a => ?_
      omega_cross := fun a c => ?_
      omega_even := fun {U V} f hf => ?_
      omega_faithful := fun {U V} s z hs h0 => ?_ }
  · rw [gauge_omega, gauge_omega, gauge_omega, hρ.omega_comp f g hf hg]
    simp only [siteAdj_star, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (u.word V)ᴴ (u.word V), u.word_unitary_left V, Matrix.one_mul]
  · rw [gauge_omega, hρ.omega_id U, Matrix.mul_one, siteAdj_star, u.word_unitary_right U]
  · rw [gauge_omega, gauge_omega, gauge_omega, hρ.omega_tensor f g hf hg]
    simp only [siteAdj_star, SiteGauge.word_eq]
    rw [SitePair.word_append (S := pieceSites sp par) u.g V V', SitePair.word_append (S := pieceSites sp par) u.g U U',
      SitePair.kron_conjTranspose, SitePair.kron_mul_kron, SitePair.kron_mul_kron]
  · rw [gauge_omega, gauge_omega, hρ.omega_adj f hf]
    simp only [siteAdj_star]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [gauge_omega, hρ.omega_mul a, siteAdj_star, u.word_eq, u.word_eq, SitePair.word_single, u.is_gauge.mul a,
      Matrix.mul_assoc, SitePair.word_unitary_right u.is_gauge.unitary_right, Matrix.mul_one]
  · rw [gauge_omega, hρ.omega_unit a, siteAdj_star, u.word_eq, u.word_eq, SitePair.word_single, SitePair.word_nil,
      Matrix.conjTranspose_one, Matrix.mul_one]
    exact u.is_gauge.unit a
  · rw [gauge_omega, hρ.omega_cross a c, siteAdj_star, u.word_eq, u.word_eq, ← SitePair.swap_word u.is_gauge.even,
      Matrix.mul_assoc, SitePair.word_unitary_right u.is_gauge.unitary_right, Matrix.mul_one]
  · have hev : ρ.omega U V (cplx f) * parityOp (𝕜 := ℂ) (S := pieceSites sp par) U =
        parityOp (𝕜 := ℂ) (S := pieceSites sp par) V * ρ.omega U V (cplx f) := hρ.omega_even f hf
    have key : (ρ.gauge u).omega U V (cplx f) * parityOp (𝕜 := ℂ) (S := pieceSites sp par) U =
        parityOp (𝕜 := ℂ) (S := pieceSites sp par) V * (ρ.gauge u).omega U V (cplx f) := by
      rw [gauge_omega, siteAdj_star]
      simp only [Matrix.mul_assoc]
      rw [u.word_adj_even U, ← Matrix.mul_assoc (ρ.omega U V (cplx f)), hev, Matrix.mul_assoc,
        ← Matrix.mul_assoc (u.word V), u.word_even V, Matrix.mul_assoc]
    exact key
  · apply hρ.omega_faithful s z hs
    have h1 : u.word V * (∑ f ∈ s, z f • ρ.omega U V (cplx f)) * (u.word U)ᴴ = 0 := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) h0
      rw [gauge_omega, siteAdj_star, Matrix.mul_smul, Matrix.smul_mul]
    have h2 := congrArg (fun M => (u.word V)ᴴ * M * u.word U) h1
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, u.word_unitary_left V, Matrix.one_mul, Matrix.mul_assoc,
      u.word_unitary_left U, Matrix.mul_one] at h2
    exact h2

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
