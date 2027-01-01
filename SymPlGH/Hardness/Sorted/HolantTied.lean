module

public import SymPlGH.Hardness.Sorted.FrameAccess
public import SymPlGH.Hardness.Sorted.CyclesTied
public import SymPlGH.Hardness.Sorted.HolantSubPalette
public import SymPlGH.Bridge.Palette.PaletteExtension

/-!
# Tied edges paid for palettes known through Holant access

Theorem 27.1 and Lemma 21.2, for a palette of atoms of arbitrary arity
whose plane Holant problem reduces to the host. The interpolation of the
graph-level payment (`binaryPaletteAccessOn_appendTied_of_prime`) is run on
plane Holant codes: every row of a binary left label `N` is replaced by
the plane two-terminal ladder of `j` parallel rows of a binary left label
`B` (two `eq3` rails joined by `j` rungs, drawn in the disc of the replaced
edge), and the value with `N` is recovered from these values when the
entries of `N` are a function of those of `B` on products of every length
(`HolantProductInterpolation`). Applied to the prime tied table, which has
product maps to every tied table, this pays every finite family of tied
tables, projections and the zero binary included
(`atomPaletteAccess_appendTied_of_prime_holant`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles
open PlanarHom.Complexity.MixedCode PlanarHom.ProductCompatibility
open PlanarHom.Boolean (Cube)
open scoped Classical Matrix

/-- A matrix on the colours as a binary signature. -/
def binaryOfColours {K : Type} {d : ℕ} (B : Fin d → Fin d → K) : SymPlGH.Statement.Signature K d :=
  ⟨2, fun a => B (a 0) (a 1)⟩

/-- A cube matrix as a binary signature on the colours `Fin d`. -/
def binSig {e d : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) (A : CubeMatrix e F.K) :
    SymPlGH.Statement.Signature F.K d :=
  ⟨2, fun a => A (cube (a 0)) (cube (a 1))⟩

/-- The palette has the identity binary on the right. -/
def HasIdentityRight {K : Type} [Zero K] [One K] {d : ℕ} (pal : SymPlGH.Statement.Palette K d) : Prop :=
  ∃ σ ∈ pal.right, ∃ hσ : σ.arity = 2, ∀ x : Fin 2 → Fin d,
    σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 then 1 else 0

/-- The palette has the ternary equality on the left. -/
def HasEqualityLeft {K : Type} [Zero K] [One K] {d : ℕ} (pal : SymPlGH.Statement.Palette K d) : Prop :=
  ∃ σ ∈ pal.left, ∃ hσ : σ.arity = 3, ∀ x : Fin 3 → Fin d,
    σ.table (x ∘ Fin.cast hσ) = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

/-- **Product interpolation on plane Holant codes** (Lemma 21.2 at the Holant
level). Let a palette over an exact field have the ternary equality on the
left, the identity on the right and a binary left label `B`, and let `N` be a
binary table vanishing where `B` does, whose entries on products of every
length are a function of those of `B`. Then access of the palette gives
access of the palette with `N` added on the left. -/
def HolantProductInterpolation : Prop :=
  ∀ {h d : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (pal : SymPlGH.Statement.Palette F.K d) (B N : Fin d → Fin d → F.K),
    binaryOfColours B ∈ pal.left → HasEqualityLeft pal → HasIdentityRight pal →
    (∀ x y, B x y = 0 → N x y = 0) →
    HasProductMaps (fun p : Fin d × Fin d => B p.1 p.2) (fun p => N p.1 p.2) →
    AtomPaletteAccess host (exactPresentation F pal) →
    AtomPaletteAccess host (exactPresentation F (pal.extend [binaryOfColours N] []))

variable {d : ℕ}

/-- Extending a palette on the left twice is extending once by the concatenation. -/
theorem extend_extend_left {K : Type} (pal : SymPlGH.Statement.Palette K d)
    (L M : List (SymPlGH.Statement.Signature K d)) :
    (pal.extend L []).extend M [] = pal.extend (L ++ M) [] := by
  simp [SymPlGH.Statement.Palette.extend, List.append_assoc]

/-- Extending a palette keeps the identity on the right. -/
theorem HasIdentityRight.extend {K : Type} [Zero K] [One K] {pal : SymPlGH.Statement.Palette K d}
    (h : HasIdentityRight pal) (L R : List (SymPlGH.Statement.Signature K d)) :
    HasIdentityRight (pal.extend L R) := by
  obtain ⟨σ, hσ, rest⟩ := h
  exact ⟨σ, List.mem_append_left _ hσ, rest⟩

/-- Extending a palette keeps the ternary equality on the left. -/
theorem HasEqualityLeft.extend {K : Type} [Zero K] [One K] {pal : SymPlGH.Statement.Palette K d}
    (h : HasEqualityLeft pal) (L R : List (SymPlGH.Statement.Signature K d)) :
    HasEqualityLeft (pal.extend L R) := by
  obtain ⟨σ, hσ, rest⟩ := h
  exact ⟨σ, List.mem_append_left _ hσ, rest⟩

/-- **A finite family of product-interpolated tables.** Iterating
`HolantProductInterpolation` pays any finite family of tables, each vanishing
where a binary left label `B j` of the palette does and with product maps from
it. -/
theorem atomPaletteAccess_appendFamily_of_interpolation (interp : HolantProductInterpolation)
    {h a : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (pal : SymPlGH.Statement.Palette F.K d) (B N : Fin a → Fin d → Fin d → F.K)
    (hB : ∀ j, binaryOfColours (B j) ∈ pal.left) (eq : HasEqualityLeft pal) (id : HasIdentityRight pal)
    (zero : ∀ j x y, B j x y = 0 → N j x y = 0)
    (products : ∀ j, HasProductMaps (fun p : Fin d × Fin d => B j p.1 p.2) (fun p => N j p.1 p.2))
    (access : AtomPaletteAccess host (exactPresentation F pal)) :
    AtomPaletteAccess host
      (exactPresentation F (pal.extend (List.ofFn fun j => binaryOfColours (N j)) [])) := by
  induction a with
  | zero =>
    have same : pal.extend (List.ofFn fun j : Fin 0 => binaryOfColours (N j)) [] = pal := by
      simp [SymPlGH.Statement.Palette.extend]
    rw [same]
    exact access
  | succ a ih =>
    have prev := ih (fun j => B j.castSucc) (fun j => N j.castSucc) (fun j => hB j.castSucc)
      (fun j => zero j.castSucc) (fun j => products j.castSucc)
    let L := List.ofFn fun j : Fin a => binaryOfColours (N j.castSucc)
    have next := interp host F (pal.extend L []) (B (Fin.last a)) (N (Fin.last a))
      (List.mem_append_left _ (hB (Fin.last a)))
      (eq.extend L []) (id.extend L []) (zero (Fin.last a)) (products (Fin.last a)) prev
    rw [extend_extend_left] at next
    have list : List.ofFn (fun j : Fin (a + 1) => binaryOfColours (N j)) =
        L ++ [binaryOfColours (N (Fin.last a))] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [list]
    exact next

/-- **Tied tables from the prime tied table, at the Holant level**
(for Theorem 37.6). If the prime tied table of a frame group is a left
label of a palette with the ternary equality on the left and the identity
on the right, and the palette has access, then so has the palette extended
by any finite family of tied tables, projections and the zero binary
included. -/
theorem atomPaletteAccess_appendTied_of_prime_holant (interp : HolantProductInterpolation)
    {h e d a : ℕ} {G : Type} [Fintype G]
    (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (pal : SymPlGH.Statement.Palette F.K d)
    (idRight : HasIdentityRight pal) (eqLeft : HasEqualityLeft pal)
    (group : Fin e → G) (prime : G × Bool → ℕ) (hprime : ∀ j, (prime j).Prime)
    (separate : Function.Injective prime)
    (hprimeSig : binSig F cube (Matrix.of fun x y => tiedBinaryWeight group (fun j => (prime j : F.K)) x y)
      ∈ pal.left)
    (access : SymPlGH.Hardness.Sorted.AtomPaletteAccess host (exactPresentation F pal))
    (weight : Fin a → G × Bool → F.K) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host (exactPresentation F (pal.extend
      (List.ofFn fun j => binSig F cube (Matrix.of fun x y => tiedBinaryWeight group (weight j) x y)) [])) := by
  let _ : CharZero F.K := F.charZero
  let B : Fin d → Fin d → F.K := fun x y => tiedBinaryWeight group (fun j => (prime j : F.K)) (cube x) (cube y)
  let N (j : Fin a) : Fin d → Fin d → F.K := fun x y => tiedBinaryWeight group (weight j) (cube x) (cube y)
  have nonzero (x y : Fin d) : B x y ≠ 0 := by
    simp only [B, tiedBinaryWeight]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hprime _).ne_zero
  have products (j : Fin a) :
      HasProductMaps (fun p : Fin d × Fin d => B p.1 p.2) (fun p => N j p.1 p.2) :=
    hasProductMaps_of_read _ _ _ _ (fun p : Fin d × Fin d => (cube p.1, cube p.2))
      (tiedBinaryWeight_hasProductMaps group prime hprime separate (weight j))
      (fun _ _ => rfl) (fun _ _ => rfl)
  exact atomPaletteAccess_appendFamily_of_interpolation interp host F pal (fun _ => B) N
    (fun _ => hprimeSig) eqLeft idRight
    (fun j x y hz => absurd hz (nonzero x y)) products access

end SymPlGH.Hardness.Sorted.Cycles
