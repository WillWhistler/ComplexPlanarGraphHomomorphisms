module

public import SymPlGH.Decision.Even.Open.Corners
public import SymPlGH.Decision.Even.Open.CornersQ
public import SymPlGH.Paper.Section14Readouts
public import SymPlGH.Paper.Section14WireSystemLaws
public import SymPlGH.Paper.Section14NamesLeftTensor
public import SymPlGH.Paper.Section14NamesDiagram
public import SymPlGH.Decision.Even.Open.EvenMovesAt

/-!
# Printed statements of Section 14, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_14_4_printed`: Lemma 14.4 (the corner projections).
* `lemma_14_6_printed`: Lemma 14.6 (the corner law for readouts).
* `lemma_14_7_printed`: Lemma 14.7 (the wire system: stretches, the vertex rule, passed readouts).
* `lemma_14_8_printed`: Lemma 14.8 (the contraction of a vertex of degree two).
* `lemma_14_9_printed`: Lemma 14.9 (shaded bigons and doubled leaves).
* `lemma_14_45_printed`: Lemma 14.45 (names, (NR1) to (NR4)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

/-! ### Lemma 14.4 -/

section Corners

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct
open scoped BigOperators

/-- **Lemma 14.4 (the products of corner projections)**, as printed. For a Hadamard matrix `H` of order `n`,
with the corners `P_x` of the left side and `Q_y` of the right side, for all left colours `x, x'`
and all right colours `y, y'`: `P_x P_{x'} = [x = x'] P_x`, `P_x Q_y` is expanded in the order
`Q P` with the entries of the crossing, `Q_y Q_{y'} = [y = y'] Q_y`, and `Q_y P_x` is expanded in
the order `P Q` with the entries of the crossing. -/
theorem lemma_14_4_printed {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) :
    (∀ x x' : Fin n, Pc x * Pc x' = if x' = x then Pc x else 0) ∧
    (∀ (x : Fin n) (y : Fin n),
      Pc x * Qc H y = ∑ u : Fin n, ∑ t : Fin n, star (crossingEntry H x.val y.val t.val u.val) •
        (Qc H t * Pc u)) ∧
    (∀ y y' : Fin n, Qc H y * Qc H y' = if y' = y then Qc H y else 0) ∧
    (∀ (y : Fin n) (x : Fin n),
      Qc H y * Pc x = ∑ c : Fin n, ∑ f : Fin n, crossingEntry H f.val c.val y.val x.val •
        (Pc f * Qc H c)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact ⟨fun x => x.elim0, fun x => x.elim0, fun y => y.elim0, fun y => y.elim0⟩
  · have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact ⟨Pc_mul_Pc, Pc_mul_Qc hH hn, Qc_mul_Qc hH hn, Qc_mul_Pc hH hn⟩

end Corners

/-! ### Lemmas 14.6 and 14.7 -/

section WireSystem

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Paper.Readouts SymPlGH.Paper.WireSystemLaws
open scoped BigOperators

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}

/-- **Lemma 14.6 (the corner law)**, as printed. In a wire system (a kit with its
laws), let `k` be a readout of the left side on a string `Z` and `l` a readout of the right side on
a string `Z'`. Then the corner `P_x` of the left side passes `P(k(ζ))` and `Q(l(ζ))` with the
blocks `P_{zx}[Z]` of the left passage, and with the sides exchanged the corner `Q_y` of the right
side passes `Q(l(ζ))` and `P(k(ζ))` with the blocks of the right passage. -/
theorem lemma_14_6_printed_core (laws : KitLaws Kt letters decs) {Z Z' : Word} {k l : ℕ → List ℕ → ℂ}
    (hk : IsReadout Kt false Z k) (hl : IsReadout Kt true Z' l) :
    CornerLawP Kt.q Kt.dim (Kt.pass false) Z (fun ζ => jLeaf Kt.H false (fun x => k x ζ)) ∧
    CornerLawP Kt.q Kt.dim (Kt.pass false) Z' (fun ζ => jLeaf Kt.H true (fun y => l y ζ)) ∧
    CornerLawQ Kt.q Kt.H Kt.dim (Kt.pass true) Z' (fun ζ => jLeaf Kt.H true (fun y => l y ζ)) ∧
    CornerLawQ Kt.q Kt.H Kt.dim (Kt.pass true) Z (fun ζ => jLeaf Kt.H false (fun x => k x ζ)) := by
  have hkopp : OppSquareL Kt.q Kt.H Kt.dim (Kt.pass true) Z k := by simpa using hk.2
  have hlopp : OppSquareR Kt.q Kt.H Kt.dim (Kt.pass false) Z' l := by simpa using hl.2
  exact ⟨cornerLawP_own Kt.H hk.1, cornerLawP_opp Kt.H laws.hadamard laws.q_ne hlopp,
    cornerLawQ_own laws.hadamard laws.q_ne hl.1, cornerLawQ_opp laws.hadamard laws.q_ne hkopp⟩

/-- Readouts as factors of a stretch satisfy the conditions of both corners. -/
theorem leavesPass_of_readouts (Fs : List Fringe) (hFs : ∀ F ∈ Fs, IsReadout Kt F.s F.w F.T) :
    LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) Fs ∧
      LeavesPassQ (H := Kt.H) Kt.dim (Kt.pass true) Fs := by
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · obtain ⟨own, opp⟩ := hFs F hF
    rcases hs : F.s with _ | _
    · rw [hs] at own
      simpa using own
    · rw [hs] at opp
      simpa using opp
  · obtain ⟨own, opp⟩ := hFs F hF
    rcases hs : F.s with _ | _
    · rw [hs] at opp
      simpa using opp
    · rw [hs] at own
      simpa using own

/-- **Lemma 14.7 (the corner law, the vertex rule and the readout, for a wire system)**, as printed. Fix a wire system (a kit with its laws).
(a) The corner law for a stretch: a stretch `F` of readouts on the string `Y` satisfies, for all
left colours `x, z`, `P_x F(η) = Σ_z F(P_{zx}[Y] η) P_z` and `P_x F(η) P_z = F(P_{zx}[Y] η) P_z`,
and the same with the sides exchanged. (b) The vertex rule: for a string `Y` of wire types, a
colour `x` and colours `z₁, …, z_d` of one side, `P_{z_d x}[Y] ⋯ P_{z₁ x}[Y]` is `P_{z₁ x}[Y]` when
the colours are equal and zero otherwise, and `Σ_z P_{zx}[Y] = I`. (c) A readout that is passed:
for a readout `k` on `Z` and a string `X`, `k^X` is a readout of the same side on `X^∨ Z X`; and the
product of two readouts of one side on `Z` and `Z'` is a readout on `Z Z'`. -/
theorem lemma_14_7_printed_core (laws : KitLaws Kt letters decs) :
    -- (a)
    (∀ (Fs : List Fringe), (∀ F ∈ Fs, IsReadout Kt F.s F.w F.T) →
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
              (fringeProd Kt.H Fs η' * Qc Kt.H c)))) ∧
    -- (b)
    (∀ (s : Bool) (Y : Word), MagicBlocks.OnWord letters Y → ∀ x : ℕ, x < Kt.q →
      (∀ (zs : List ℕ) (z : ℕ) (a b : List ℕ), Valid Kt.dim Y a → Valid Kt.dim Y b →
        blockProd Kt.dim Kt.q (Kt.pass s) Y x z zs a b =
          if ∀ w ∈ zs, w = z then wordBlock Kt.q (Kt.pass s) Y z x a b else 0) ∧
      (∀ (a b : List ℕ), Valid Kt.dim Y a → Valid Kt.dim Y b →
        ∑ z : Fin Kt.q, wordBlock Kt.q (Kt.pass s) Y z.val x a b = if a = b then 1 else 0)) ∧
    -- (c)
    (∀ (s : Bool) {X Z : Word}, MagicBlocks.OnWord letters X → ∀ {T : ℕ → List ℕ → ℂ},
      IsReadout Kt s Z T →
        IsReadout Kt s (WordNode.dualWord X ++ (Z ++ X)) (stripVal Kt.q (Kt.pass s) X Z.length T)) ∧
    (∀ (s : Bool) {Z Z' : Word} {T T' : ℕ → List ℕ → ℂ}, IsReadout Kt s Z T → IsReadout Kt s Z' T' →
      IsReadout Kt s (Z ++ Z') (fun p y => T p (y.take Z.length) * T' p (y.drop Z.length))) := by
  refine ⟨fun Fs hFs => ?_, fun s Y hY x hx => ⟨vertexRule_prod (laws.magic s) Y hY x hx,
      fun a b va vb => vertexRule_sum (laws.magic s) Y hY x hx a b va vb⟩,
    fun s _ _ hX _ hT => isReadout_passed laws s hX hT,
    fun s _ _ _ _ hT hT' => isReadout_mul laws s hT hT'⟩
  obtain ⟨hP, hQ⟩ := leavesPass_of_readouts Fs hFs
  have both := cornerLaw_stretch laws.hadamard laws.q_ne (dim := Kt.dim) (hL := Kt.pass false)
    (hR := Kt.pass true) Fs
  exact ⟨both.1 hP, both.2 hQ⟩

end WireSystem

/-! ### Lemmas 14.8 and 14.9 -/

section Moves

open SymPlGH.Decision.Even.Open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even (PlaneMaps)

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **Lemma 14.8 (contraction)**, as printed, in the form of the states of the diagrams: at every
state with the invariant whose graph has an unprotected vertex of degree two with two distinct
neighbours (the move M2 at either dart of its centre) has a list of states with the invariant, on
fewer darts (the graph with the vertex contracted), whose values give its value
(`MoveTransitions`). -/
theorem lemma_14_8_printed_core (laws : KitLaws Kt letters decs) :
    MoveTransitions Kt (OpenInv Kt letters decs PM) fun st d => M2At st.S st.markedP d :=
  m2_moveTransitions laws

/-- **Lemma 14.9 (the shaded bigon)**, as printed, in the form of the states of the
diagrams, for a wire system with base vectors whose closed trees are plane. (a) A shaded bigon
whose two edges have different faces on their other sides, and a separating (outer) shaded bigon,
have lists of states with the invariant on the graph with the two edges deleted whose values give
its value (`MoveTransitions`, at the mark colours below `n` for the separating bigon). (b) The same
holds for a doubled leaf that is not protected and whose bigon is shaded and not the outer face,
with the leaf deleted. -/
theorem lemma_14_9_printed_core (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM) :
    -- (a)
    MoveTransitions Kt (OpenInv Kt letters decs PM)
        (fun st d => BigonAt st.S st.OuterP d ∧ st.C.faceColour d = true) ∧
      MoveTransitionsQ Kt (OpenInv Kt letters decs PM)
        (fun st d => OuterBigonAt st.S st.C st.OuterP st.markedP d) ∧
    -- (b)
      MoveTransitionsQ Kt (OpenInv Kt letters decs PM)
        (fun st d => LeafAt st.S st.OuterP st.markedP d ∧ st.C.faceColour d = true) :=
  ⟨bb_moveTransitions laws, bo_moveTransitions laws,
    bl_moveTransitionsQ laws (lx_transitionsQ laws hcl) (ly_transitionsQ laws hcl) (lyd_transitionsQ laws hcl)⟩

end Moves

/-! ### Lemma 14.45 -/

section Names

open SymPlGH.Paper.Names SymPlGH.Evaluation.Odd.Record Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **Lemma 14.45 (Step 7: names)**, as printed, in the terms of the lifts (a group `H` of lifts, the
letters acting by `σ`, the numbers on which the lifts act) and of the library. (NR1) The name of
a number does not change along a string, nor where its letter passes on its left a local tensor
between strings of displacement wires whose renumbering fixes it. (NR2) Across the edge of a disc
the name `x` on the side of the port becomes `𝐠 x` on the side of the front, whatever the place at
which the edge meets the letters. (NR3) The lists of consecutive discs multiply, and the list of
the root is the identity. (NR4) Label legs follow the tree: the slot read by a letter at a gap of
lift `l'` is the slot read at a gap of lift `l` moved by the twist of the lifts, and as an
identity of diagrams the twist carries the reader at one lift to the reader at the other and
passes every word. -/
theorem lemma_14_45_printed_core :
    -- (NR1)
    (∀ {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {X : Type} [MulAction H X],
      (∀ (w : List (Fin n)) (ς : H) (ν : X), name (leftLift σ w ς) ν = name ς (wordPerm σ w • ν)) ∧
      (∀ (u v : List (Fin n)), (∀ a ∈ u, σ a = 1) → (∀ a ∈ v, σ a = 1) → ∀ (ς g : H) (ν : X),
        g • ν = ν → name (leftLift σ u ς) ν = name (leftLift σ v ς) (g • ν))) ∧
    -- (NR2)
    (∀ {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {X : Type} [MulAction H X],
      (∀ (ςp g ςm : H) (x : X), name ςp (g • ςm • x) = discList ςp g ςm • x) ∧
      (∀ (w : List (Fin n)) (ςp g ςm : H),
        discList (leftLift σ w ςp) ((wordPerm σ w)⁻¹ * g * wordPerm σ w) (leftLift σ w ςm) =
          discList ςp g ςm)) ∧
    -- (NR3)
    (∀ {H : Type} [Group H],
      (∀ (m : ℕ) (l : Fin (m + 1) → H) (g : Fin m → H),
        (List.ofFn fun j => discList (l j.castSucc) (g j) (l j.succ)).prod =
          discList (l 0) (List.ofFn g).prod (l (Fin.last m))) ∧
      (∀ ρ : H, discList ρ 1 ρ = 1)) ∧
    -- (NR4)
    (∀ {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
      {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
      {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
      {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}, SlotTwist T A act readers hreaders τ →
      (∀ (l l' : H) (a : Fin n) (i : Fin (R.readerCount (T.lo l a))),
        τ (l'⁻¹ * l) ⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) i⟩ =
          ⟨R.letterSort (T.lo l' a),
            R.readerSlot (T.lo l' a) (Fin.cast ((hreaders l a).trans (hreaders l' a).symm) i)⟩) ∧
      ∀ (laws : R.Laws), TwistLaws R A act → TwistsLetters A T laws →
        ∀ (b d : H) (a : Fin n) (i : Fin (readers a)),
          (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) *
              T.liftedReader readers hreaders b a i =
            T.liftedReader readers hreaders d a i *
              (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) ∧
          τ (d⁻¹ * b) ⟨R.letterSort (T.lo b a), R.readerSlot (T.lo b a) (Fin.cast (hreaders b a).symm i)⟩ =
            ⟨R.letterSort (T.lo d a), R.readerSlot (T.lo d a) (Fin.cast (hreaders d a).symm i)⟩ ∧
          ∀ w : List (Fin n), (wordPassageAt T.σ (T.passage laws) w d).cinv *
              ((1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) ⊗ₖ A (d⁻¹ * b)) *
              (wordPassageAt T.σ (T.passage laws) w b).c =
            A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K)) :=
  ⟨fun σ => names_N1_full σ, fun σ => ⟨names_N2, names_N2_place σ⟩, ⟨names_N3, names_N3_root⟩,
    fun hτ => ⟨names_N4 hτ, fun laws hA hT b d a i => names_N4_diagram laws hA hT hτ b d a i⟩⟩

end Names

end SymPlGH.Paper.PrintedFirstB
