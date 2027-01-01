module

public import SymPlGH.Decision.Even.Open.BlackFace
public import SymPlGH.Decision.Even.Open.KitLaws
public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.Degree.DegreeTwo

/-!
# Lemma 14.7(a) and (b): the corner law for a stretch and the vertex rule

A wire system is read as a kit (`OpenKit`) with its laws (`KitLaws`): the Hadamard matrix `H` of
order `n = Kt.q`, the passages `Kt.pass s` of the colour of the side `s` (`false` the left side)
through the wire types (magic arrays of blocks, `MagicBlocks`), and the listed readouts
`Kt.decEntry s d` on the strings `Kt.decWord s d`. The block `P_{zx}[Y]` of the passage of a
string `Y` is `wordBlock n h Y z x` (output colour `z`, input colour `x`), a matrix on the
assignments of `Y`; products of such matrices are sums `sumOver dim Y`.

A stretch is a product `fringeProd H Fs` of hanging factors (`Fringe`): `jLeaf H s T = Σ_x T(x) R_x`
for the corner projections `R_x` of the side `s`. It passes the corner of the left side when each
factor satisfies the condition of its side (`LeavesPassP`: a factor of the left side absorbs the
left passage, a factor of the right side lets the left colour slide), and likewise for the right
side (`LeavesPassQ`).

* `cornerLaw_stretch`: Lemma 14.7(a), both sides, both identities.
* `IsListedReadout`, `leavesPass_of_listed`, `cornerLaw_listedStretch`: a stretch of listed
  readouts of a wire system passes the corners of both sides.
* `blockProd`, `vertexRule_prod`, `vertexRule_sum`: Lemma 14.7(b).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemLaws

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Corner

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-- **Lemma 14.7(a)** (the corner law for a stretch): for a stretch `F = fringeProd H Fs` on the
string `Y = fringeWord Fs` whose factors pass the corner of the left side, and all left colours
`x, z`, `P_x F(η) = Σ_z F(P_{zx}[Y] η) P_z` and `P_x F(η) P_z = F(P_{zx}[Y] η) P_z`; the same with
the sides exchanged, for the corners `Q_y` and the right passage. -/
theorem cornerLaw_stretch (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0) {dim : ℕ → ℕ} {hL hR : Blocks ℂ}
    (Fs : List Fringe) :
    (LeavesPassP (H := H) dim hL Fs → ∀ (x z : Fin n) (η : List ℕ), Valid dim (fringeWord Fs) η →
      Pc x * fringeProd H Fs η =
        ∑ j : Fin n, sumOver dim (fringeWord Fs)
          (fun η' => wordBlock n hL (fringeWord Fs) j.val x.val η' η • (fringeProd H Fs η' * Pc j)) ∧
      Pc x * fringeProd H Fs η * Pc z =
        sumOver dim (fringeWord Fs)
          (fun η' => wordBlock n hL (fringeWord Fs) z.val x.val η' η • (fringeProd H Fs η' * Pc z))) ∧
    (LeavesPassQ (H := H) dim hR Fs → ∀ (y c : Fin n) (η : List ℕ), Valid dim (fringeWord Fs) η →
      Qc H y * fringeProd H Fs η =
        ∑ j : Fin n, sumOver dim (fringeWord Fs)
          (fun η' => wordBlock n hR (fringeWord Fs) j.val y.val η' η • (fringeProd H Fs η' * Qc H j)) ∧
      Qc H y * fringeProd H Fs η * Qc H c =
        sumOver dim (fringeWord Fs)
          (fun η' => wordBlock n hR (fringeWord Fs) c.val y.val η' η • (fringeProd H Fs η' * Qc H c))) := by
  refine ⟨fun hP x z η hη => ?_, fun hQ y c η hη => ?_⟩
  · have law := cornerLawP_fringeProd hH hn Fs hP
    exact ⟨law x η hη, cornerLawP_sandwich law x z η hη⟩
  · have law := cornerLawQ_fringeProd hH hn Fs hQ
    exact ⟨law y η hη, cornerLawQ_sandwich hH hn law y c η hη⟩

end Corner

section Kit

/-- A hanging factor that is a listed readout of the side of the factor. -/
def IsListedReadout (Kt : OpenKit) (decs : Bool → List ℕ) (F : Fringe) : Prop :=
  ∃ d ∈ decs F.s, F.w = Kt.decWord F.s d ∧ F.T = Kt.decEntry F.s d

/-- The listed readouts of a wire system satisfy the conditions of both corners. -/
theorem leavesPass_of_listed {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    (laws : KitLaws Kt letters decs) (Fs : List Fringe) (listed : ∀ F ∈ Fs, IsListedReadout Kt decs F) :
    LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) Fs ∧ LeavesPassQ (H := Kt.H) Kt.dim (Kt.pass true) Fs := by
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · obtain ⟨d, hd, hw, hT⟩ := listed F hF
    rcases hs : F.s with _ | _
    · rw [hs] at hd hw hT
      simp only [Bool.false_eq_true, ite_false]
      rw [hw, hT]
      exact laws.decOwn false d hd
    · rw [hs] at hd hw hT
      simp only [ite_true]
      rw [hw, hT]
      exact laws.decOppR d hd
  · obtain ⟨d, hd, hw, hT⟩ := listed F hF
    rcases hs : F.s with _ | _
    · rw [hs] at hd hw hT
      simp only [Bool.false_eq_true, ite_false]
      rw [hw, hT]
      exact laws.decOppL d hd
    · rw [hs] at hd hw hT
      simp only [ite_true]
      rw [hw, hT]
      exact laws.decOwn true d hd

/-- **Lemma 14.7(a) for a wire system**: a stretch of hanging listed readouts of a wire system
satisfies the corner law at the corners of both sides. -/
theorem cornerLaw_listedStretch {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    (laws : KitLaws Kt letters decs) (Fs : List Fringe) (listed : ∀ F ∈ Fs, IsListedReadout Kt decs F) :
    (∀ (x z : Fin Kt.q) (η : List ℕ), Valid Kt.dim (fringeWord Fs) η →
      Pc x * fringeProd Kt.H Fs η =
        ∑ j : Fin Kt.q, sumOver Kt.dim (fringeWord Fs)
          (fun η' => wordBlock Kt.q (Kt.pass false) (fringeWord Fs) j.val x.val η' η •
            (fringeProd Kt.H Fs η' * Pc j)) ∧
      Pc x * fringeProd Kt.H Fs η * Pc z =
        sumOver Kt.dim (fringeWord Fs)
          (fun η' => wordBlock Kt.q (Kt.pass false) (fringeWord Fs) z.val x.val η' η •
            (fringeProd Kt.H Fs η' * Pc z))) ∧
    (∀ (y c : Fin Kt.q) (η : List ℕ), Valid Kt.dim (fringeWord Fs) η →
      Qc Kt.H y * fringeProd Kt.H Fs η =
        ∑ j : Fin Kt.q, sumOver Kt.dim (fringeWord Fs)
          (fun η' => wordBlock Kt.q (Kt.pass true) (fringeWord Fs) j.val y.val η' η •
            (fringeProd Kt.H Fs η' * Qc Kt.H j)) ∧
      Qc Kt.H y * fringeProd Kt.H Fs η * Qc Kt.H c =
        sumOver Kt.dim (fringeWord Fs)
          (fun η' => wordBlock Kt.q (Kt.pass true) (fringeWord Fs) c.val y.val η' η •
            (fringeProd Kt.H Fs η' * Qc Kt.H c))) := by
  obtain ⟨hP, hQ⟩ := leavesPass_of_listed laws Fs listed
  have both := cornerLaw_stretch laws.hadamard laws.q_ne (dim := Kt.dim) (hL := Kt.pass false)
    (hR := Kt.pass true) Fs
  exact ⟨both.1 hP, both.2 hQ⟩

end Kit

section Vertex

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- The product `P_{z₁x}[Y] P_{z₂x}[Y] ⋯ P_{z_d x}[Y]` of blocks of the passage of a string `Y`
at one input colour `x`, for the colours `z :: zs`. -/
def blockProd (dim : ℕ → ℕ) (n : ℕ) (h : Blocks K) (Y : Word) (x : ℕ) : ℕ → List ℕ → List ℕ → List ℕ → K
  | z, [], a, b => wordBlock n h Y z x a b
  | z, z' :: zs, a, b => sumOver dim Y (fun c => wordBlock n h Y z x a c * blockProd dim n h Y x z' zs c b)

/-- **Lemma 14.7(b)** (the vertex rule, products): for a string `Y` of wire types of the system,
a colour `x` and colours `z, z₂, …, z_d` of one side, the product of the blocks
`P_{zx}[Y] P_{z₂x}[Y] ⋯ P_{z_d x}[Y]` is `P_{zx}[Y]` when all the colours are equal and `0`
otherwise. -/
theorem vertexRule_prod (M : MagicBlocks dim letters n h) (Y : Word) (old : MagicBlocks.OnWord letters Y)
    (x : ℕ) (hx : x < n) :
    ∀ (zs : List ℕ) (z : ℕ) (a b : List ℕ), Valid dim Y a → Valid dim Y b →
      blockProd dim n h Y x z zs a b = if ∀ w ∈ zs, w = z then wordBlock n h Y z x a b else 0
  | [], z, a, b, _, _ => by simp [blockProd]
  | z' :: zs, z, a, b, va, vb => by
      have step : blockProd dim n h Y x z (z' :: zs) a b =
          sumOver dim Y (fun c => wordBlock n h Y z x a c *
            (if ∀ w ∈ zs, w = z' then wordBlock n h Y z' x c b else 0)) :=
        sumOver_congr' dim Y fun c vc => by rw [vertexRule_prod M Y old x hx zs z' c b vc vb]
      rw [step]
      by_cases all : ∀ w ∈ zs, w = z'
      · simp only [ite_eq_left all]
        rw [M.wordBlock_orthogonal Y old x z z' hx a b va vb]
        by_cases e : z = z'
        · subst e
          have all' : ∀ w ∈ z :: zs, w = z := by
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · rfl
            · exact all w hw
          rw [ite_eq_left rfl, ite_eq_left all']
        · have none : ¬ ∀ w ∈ z' :: zs, w = z := fun hall => e (hall z' List.mem_cons_self).symm
          rw [ite_eq_right e, ite_eq_right none]
      · have none : ¬ ∀ w ∈ z' :: zs, w = z := by
          intro hall
          apply all
          intro w hw
          rw [hall w (List.mem_cons_of_mem z' hw), ← hall z' List.mem_cons_self]
        simp only [ite_eq_right all, ite_eq_right none, mul_zero]
        exact sumOver_zero' dim Y

/-- **Lemma 14.7(b)** (the vertex rule, sums): `Σ_z P_{zx}[Y] = I` for a string `Y` of wire types of
the system and a colour `x`. -/
theorem vertexRule_sum (M : MagicBlocks dim letters n h) (Y : Word) (old : MagicBlocks.OnWord letters Y)
    (x : ℕ) (hx : x < n) (a b : List ℕ) (va : Valid dim Y a) (vb : Valid dim Y b) :
    ∑ z : Fin n, wordBlock n h Y z.val x a b = if a = b then 1 else 0 :=
  M.wordBlock_column Y old x hx a b va vb

end Vertex

end SymPlGH.Paper.WireSystemLaws
