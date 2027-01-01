module

public import SymPlGH.Paper.OddMomentStableGivesPrinted
public import SymPlGH.Paper.ContextLemma

/-!
# Lemma 43.7 with the memberships (H1) to (H3) as printed

`stable_gives_printed`: Lemma 43.7 at a stable interval, with the conclusion that the memberships (H1) to (H3) of
the context lemma (`ContextLemma.H1`, `ContextLemma.H2`, `ContextLemma.H3`) hold for the symmetry `stSpaces l`, the
listed maps, the passages of the central letters and the comparisons, the generators being the cups, the exchanges
and the further tensors (`cupsExchangesStates`); (H2) is stated for every generator.

As in the printed proof, each map tested by (H1) to (H3) is a map between standard strings with at most `G(l)`
exchangeable wires in the two strings together (Table 43.lengths: an appending of a remainder adds at most `n_cmp`,
a listed map or a further tensor has at most `l`; `wlen_enc_le_encLen`, `encLen_gen`), so it lies in the space `H` by the
first assertion; the first half of (H2) holds because every map commutes with the passages of the central letters
(`central_slideWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile SymPlGH.Decision.Bounded
open SymPlGH.Paper.OddMomentSharp SymPlGH.Paper.ContextLemma

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

/-- The passage of an exchangeable wire through a string of remainders and exchangeable wires is its
half-braiding. -/
theorem central_pass_letter (Z : CentralLetters D d) (a : Bool) :
    ∀ X : Word (Bool ⊕ κ), (centralPassages R Z).pass (.letter a) X = Z.hb a (real (gl R D) X)
  | .empty => (Z.unit a).symm
  | .letter (.inl _) => rfl
  | .letter (.inr _) => rfl
  | .tensor X₁ X₂ => by
    simp only [LetterPassages.pass]
    rw [central_pass_letter Z a X₁, central_pass_letter Z a X₂]
    exact (Z.tensor a _ _).symm

/-- **Every exchangeable wire passes every map** between strings of remainders and exchangeable wires, by the
naturality of the half-braidings of the central letters. -/
theorem central_slideWord (Z : CentralLetters D d) {X Y : Word (Bool ⊕ κ)}
    (g : real (gl R D) X ⟶ real (gl R D) Y) (a : Bool) : SlideWord (centralPassages R Z) (.letter a) g := by
  unfold SlideWord
  rw [central_pass_letter, central_pass_letter]
  exact Z.natural a g

/-- The bound on the exchangeable wires that reading a string adds to a standard string: one for each exchangeable
wire and `n_cmp` for each remainder. -/
def encLen (nCmp : ℕ) : Word (Bool ⊕ κ) → ℕ
  | .empty => 0
  | .letter (.inl _) => 1
  | .letter (.inr _) => nCmp
  | .tensor X Y => encLen nCmp X + encLen nCmp Y

/-- **The standard strings of an encoding**: reading `X` from `R_i U` gives standard strings with at most
`|U| + encLen X` exchangeable wires. -/
theorem wlen_enc_le_encLen (P : LetterPassages κ Bool R D) (E : Decompositions κ Bool R D) {nCmp : ℕ}
    (hEl : ∀ i k, ∀ x ∈ E.blocks i k, wlen x.2.1 ≤ nCmp) :
    ∀ (X : Word (Bool ⊕ κ)) (i : Option κ) (U : Word Bool), ∀ q ∈ enc P E X i U,
      wlen q.2.1 ≤ wlen U + encLen nCmp X
  | .empty, i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq
    simp [encLen]
  | .letter (.inl a), i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq
    simp only [wlen, encLen]
    omega
  | .letter (.inr l), i, U, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have := hEl i l x hx
    simp only [wlen, encLen]
    omega
  | .tensor X₁ X₂, i, U, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, q', hq', rfl⟩ := hq
    have h1 := wlen_enc_le_encLen P E hEl X₁ i U p hp
    have h2 := wlen_enc_le_encLen P E hEl X₂ p.1 p.2.1 q' hq'
    simp only [encLen]
    omega

theorem encLen_inlW (nCmp : ℕ) : ∀ B : Word Bool, encLen nCmp (ContextLemma.inlW κ B) = wlen B
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by simp only [ContextLemma.inlW, encLen, wlen, encLen_inlW nCmp U, encLen_inlW nCmp V]

theorem encLen_remW_le (nCmp : ℕ) : ∀ i : Option κ, encLen nCmp (ContextLemma.remW (κ := κ) Bool i) ≤ nCmp
  | none => Nat.zero_le _
  | some _ => le_rfl

/-- **The exchangeable wires of the encodings of a generator** (Table 43.lengths): for generators of the symmetry
with at most `l + 4` exchangeable wires and listed maps with at most `l`, the two strings of a generator add at most
`l + 4 + 4 n_cmp` exchangeable wires together. -/
theorem encLen_gen (bs : RemainderMaps κ Bool R D) (P : LetterPassages κ Bool R D) (E : Decompositions κ Bool R D)
    {nCmp : ℕ} (hEl : ∀ i k, ∀ x ∈ E.blocks i k, wlen x.2.1 ≤ nCmp) {l : ℕ}
    (hbw : ∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ l)
    {gens : ∀ U V : Word Bool, Set (real D U ⟶ real D V)}
    (hgens : ∀ U V, ∀ g ∈ gens U V, wlen U + wlen V ≤ l + 4)
    {X Y : Word (Bool ⊕ κ)} {g : real (gl R D) X ⟶ real (gl R D) Y} (hg : Gen (d := d) bs P E gens X Y g) :
    encLen nCmp X + encLen nCmp Y ≤ l + 4 + 4 * nCmp := by
  induction hg with
  | @sym U V g hg =>
    have := hgens U V g hg
    rw [encLen_inlW, encLen_inlW]
    omega
  | @listed i j x =>
    have h1 := hbw i j x
    have h2 := encLen_remW_le (κ := κ) nCmp i
    have h3 := encLen_remW_le (κ := κ) nCmp j
    simp only [encLen, encLen_inlW]
    omega
  | passage a m =>
    simp only [encLen]
    omega
  | comparison i m x hx =>
    have h1 := hEl i m x hx
    have h2 := encLen_remW_le (κ := κ) nCmp i
    have h3 := encLen_remW_le (κ := κ) nCmp x.1
    simp only [encLen, encLen_inlW]
    omega
  | adjoint _ ih => omega

/-- **(H2) for every generator and (H3)** from the spaces `H` being everything between standard strings with at most
`G` exchangeable wires together, `G ≥ l + 4 + 4 n_cmp`. -/
theorem printed_H2_H3_of_top (𝒮 : SymmetricSpaces D d) (bs : RemainderMaps κ Bool R D) (Z : CentralLetters D d)
    (E : Decompositions κ Bool R D) {nCmp : ℕ} (hEl : ∀ i k, ∀ x ∈ E.blocks i k, wlen x.2.1 ≤ nCmp) {l G : ℕ}
    (hbw : ∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ l)
    (gens : ∀ U V : Word Bool, Set (real D U ⟶ real D V))
    (hgens : ∀ U V, ∀ g ∈ gens U V, wlen U + wlen V ≤ l + 4) (hG : l + 4 + 4 * nCmp ≤ G)
    (top : ∀ i U j V, wlen U + wlen V ≤ G → H 𝒮 bs i U j V = ⊤) :
    (∀ X Y g, Gen (d := d) bs (centralPassages R Z) E gens X Y g → H2 𝒮 bs (centralPassages R Z) E g) ∧
      H3 𝒮 bs (centralPassages R Z) E gens := by
  have mem : ∀ {i U j V} (f : normal R D i U ⟶ normal R D j V), wlen U + wlen V ≤ G →
      f ∈ H 𝒮 bs i U j V := fun f h => by rw [top _ _ _ _ h]; exact Submodule.mem_top
  refine ⟨fun X Y g hg => ⟨fun a => central_slideWord Z g a, fun i q hq q' hq' => mem _ ?_⟩, ?_, ?_⟩
  · have h1 := wlen_enc_le_encLen (centralPassages R Z) E hEl X i .empty q hq
    have h2 := wlen_enc_le_encLen (centralPassages R Z) E hEl Y i .empty q' hq'
    have h3 := encLen_gen bs (centralPassages R Z) E hEl hbw hgens hg
    simp only [wlen] at h1 h2
    omega
  · intro i j b m x hx y hy
    refine mem _ ?_
    have h1 := hbw i j b
    have h2 := hEl _ _ x hx
    have h3 := hEl _ _ y hy
    simp only [wlen]
    omega
  · intro U V g hg m x hx y hy
    refine mem _ ?_
    have h1 := hgens U V g hg
    have h2 := hEl _ _ x hx
    have h3 := hEl _ _ y hy
    simp only [wlen]
    omega

/-- The exchanges `D_a D_b → D_b D_a` of the passages, as maps between strings of exchangeable wires. -/
def exchangeGens (P : LetterPassages κ Bool R D) (U V : Word Bool) : Set (real D U ⟶ real D V) :=
  {f | ∃ (a b : Bool) (hU : U = .tensor (.letter a) (.letter b)) (hV : V = .tensor (.letter b) (.letter a)),
    f = eqToHom (congrArg (real D) hU) ≫ P.swap a b ≫ eqToHom (congrArg (real D) hV.symm)}

variable (κ R) in
/-- **The generators of Lemma 43.7**: the cups, the exchanges and the further tensors (the states on the strings of
length at most `l`). -/
def cupsExchangesStates (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (r : 𝟙_ C ⟶ D false ⊗ D true)
    (s : 𝟙_ C ⟶ D true ⊗ D false) (Z : CentralLetters D d) (l : ℕ) (U V : Word Bool) :
    Set (real D U ⟶ real D V) :=
  listGens (stGens fin r s l) U V ∪ exchangeGens (centralPassages R Z) U V

/-- The cups, exchanges and further tensors have at most `l + 4` exchangeable wires. -/
theorem wlen_cupsExchangesStates (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (r : 𝟙_ C ⟶ D false ⊗ D true)
    (s : 𝟙_ C ⟶ D true ⊗ D false) (Z : CentralLetters D d) (l : ℕ) :
    ∀ U V, ∀ g ∈ cupsExchangesStates κ R fin r s Z l U V, wlen U + wlen V ≤ l + 4 := by
  intro U V g hg
  rcases hg with hg | hg
  · rcases List.mem_append.1 (show ⟨U, V, g⟩ ∈ stGens fin r s l from hg) with hc | hst
    · simp only [cupsList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h <;>
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
        obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h')
        simp only [wlen]; omega
    · obtain ⟨w, hw, hmem⟩ := List.mem_flatMap.1 hst
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 hmem
      obtain ⟨h1, h2'⟩ := Sigma.mk.inj_iff.1 hi
      subst h1
      obtain ⟨h2, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2')
      subst h2
      have hlen := length_le_of_mem_boolLists l hw
      simp only [wlen, wlen_canonL]
      omega
  · obtain ⟨a, b, rfl, rfl, -⟩ := hg
    simp only [wlen]
    omega

/-- **Lemma 43.7, what a stable interval gives, with (H1) to (H3) as printed.** In the setting of `stable_gives`
(a family as in Lemma 43.6, `G` with (43.Gmin), a stable interval `[l, l']`, `l' = 2 (G(l) + l)`, with
`Q_l = Q_l'` and `E_l = E_l'`, the further tensors a basis of the vectors on each string of length at most `l`, and
listed maps `b_α` of length at most `l` with `∑ v_α v_α^* = Π_(i,i')`): every map between two standard strings
`R_i U` and `R_i' U'` with at most `G(l)` exchangeable wires together lies in `ctx`, and the memberships (H1) to (H3)
hold for the generators the cups, the exchanges and the further tensors, (H2) for every generator; together with the
finite tests of the word lemma and the membership of the generators in `E_l`. -/
theorem stable_gives_printed [Fintype κ] (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false)
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i))
    (dw : Word Bool → Word Bool) (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V))
    (hdw : ∀ V, wlen (dw V) = wlen V)
    (Z : CentralLetters D d) (E : Decompositions κ Bool R D) (hE : E.Isometric d) {nCmp : ℕ}
    (hEl : ∀ i k, ∀ x ∈ E.blocks i k, wlen x.2.1 ≤ nCmp)
    (G : ℕ → ℕ) (hGmin : ∀ l, 4 * (l + nCmp + 1) + 2 * l ≤ G l)
    (Rp : ∀ t : Option κ × Option κ, EndMatRep d.toComplexDagger (dR t.1 ⊗ rem R t.2)) {l : ℕ}
    (hQ : rangeQ (D := D) dR Rp (2 * (G l + l)) = rangeQ (D := D) dR Rp l)
    (hS : ∀ U V, (stSpaces (d := d) fin r s (2 * (G l + l))).S U V = (stSpaces (d := d) fin r s l).S U V)
    (bs : RemainderMaps κ Bool R D) [∀ i j, Fintype (bs.idx i j)]
    (hbw : ∀ i j (x : bs.idx i j), wlen (bs.word x) ≤ l)
    (v : ∀ {i j : Option κ} (x : bs.idx i j), real D (bs.word x) ⟶ dR i ⊗ rem R j)
    (hv : ∀ {i j : Option κ} (x : bs.idx i j), bs.map x =
      letI := pairR i
      (tensorLeftHomEquiv (real D (bs.word x)) (dR i) (rem R i) (rem R j)).symm (v x))
    (Pr : ∀ i j : Option κ, dR i ⊗ rem R j ⟶ dR i ⊗ rem R j)
    (hPr : ∀ i j, IsRangeProjection d D (dR i ⊗ rem R j) l (Pr i j))
    (hsum : ∀ i j, ∑ x : bs.idx i j, d.adjoint (v x) ≫ v x = Pr i j) :
    (∀ i U j V, wlen U + wlen V ≤ G l → H (stSpaces (d := d) fin r s l) bs i U j V = ⊤) ∧
      H1 (d := d) (stSpaces (d := d) fin r s l) bs ∧
      (∀ X Y g, Gen (d := d) bs (centralPassages R Z) E (cupsExchangesStates κ R fin r s Z l) X Y g →
        H2 (stSpaces (d := d) fin r s l) bs (centralPassages R Z) E g) ∧
      H3 (stSpaces (d := d) fin r s l) bs (centralPassages R Z) E (cupsExchangesStates κ R fin r s Z l) ∧
      AppendChecks (stSpaces (d := d) fin r s l) bs (centralPassages R Z) E (listGens (stGens fin r s l)) ∧
      (∀ g ∈ stGens fin r s l, g.2.2 ∈ (stSpaces (d := d) fin r s l).S g.1 g.2.1) := by
  obtain ⟨ch, hgen, top⟩ := stable_gives rows fin r s dR pairR dw pairW hdw Z E hE hEl G hGmin Rp hQ hS bs hbw v hv
    Pr hPr hsum
  have hG : l + 4 + 4 * nCmp ≤ G l := by have := hGmin l; omega
  obtain ⟨h2, h3⟩ := printed_H2_H3_of_top (stSpaces (d := d) fin r s l) bs Z E hEl hbw
    (cupsExchangesStates κ R fin r s Z l) (wlen_cupsExchangesStates fin r s Z l) hG top
  exact ⟨top, ⟨ch.pairs, ch.adjoints⟩, h2, h3, ch, hgen⟩

end SymPlGH.Paper.OddMoment
