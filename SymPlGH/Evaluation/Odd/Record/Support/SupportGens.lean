module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportMaps
public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePassesNeutral
public import SymPlGH.Core.BalancedCarrierMultiplication

/-!
# The generators of the support letters at a selected piece

Lemma 15.17 (the products of the blocks multiplied by `d_B^(1/2)` and the units divided
by `d_B^(1/2)`; `T_i := h_i ^B_i^o`, the lifted block cut by its central support; `U'` the same
neutral object cut at `h_i` on the left), Lemma 15.16.

At the datum with the wire letters adjoined, `R⁺ = R.adjoinWire W`, the letter supports of a selected piece over the
letter `b` use three pieces: `aj` over `V`, `ai` over `V^v` and `ab` over `b`. Their grade projections are the neutral
projections `P_x` of the lifted blocks, and the component of the reading passes the neutral ranges
(Section 15). At a component `e` under a central support `h` (`e h = e`) the cut by `h` moves through every word
and generator, so the ranges at `e` of `P_x` and of `h P_x` agree (for the support over `V`, `e P_j` is the object `U'`
of Lemma 15.17); the supports enter only through the component. The two further generators are the compressions
`P_b ψ_j P_j : [aj] → [ab]`, `P_b ψ_i P_i : [ai] → [ab]` of the inclusions of the fused wire letters by the neutral
projections of their pieces (Lemma 15.17: neutral maps are compressed by the neutral projections), multiplied by the
scales of the support pieces. The
scale `s_x` of a support piece is a square root of the multiplicity `m_x ≤ q` of the block in the wire: the opened
trace form on the range of `P_x` is `m_x` times the standard form of the block, and the product multiplied by `s_x` and
the unit divided by `s_x` make the letter algebra standard. The roots come from the field (`RootsUpTo`, the clause
`√n ∈ K` for `n ≤ q` of `ConjugationRoots`).

* `RootsUpTo L q`: the square roots `√n`, `n ≤ q`, in the field.
* `SupportGensInput`: the inputs, each stated once: the neutral projections `P` with the laws of grade projections,
  the passages of the three pieces past every letter of `R⁺` with the support passages of the neutral range at
  `aj`, the multiplicities, the laws of the two compressed maps (Lemma 15.17: both are algebra maps carrying the
  compressed units to the compressed unit of the piece over `b`, with images commuting through the passages of the
  piece over `V`), and the fibre values.
* `SupportGensInput.gens : VGens (R.adjoinWire W)` and its laws `SupportGensInput.gens_laws`; a central element
  passing the neutral ranges passes the ranges of the letter algebras of its words (`SupportGensInput.passesWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum
open SymPlGH.CopyPartition (balancedCopyScale)

/-- **The square roots `√n`, `n ≤ q`, in the field** (the clause on roots of `ConjugationRoots`). -/
def RootsUpTo (L : ExactFieldPresentation) (q : ℕ) : Prop :=
  ∀ n ≤ q, ∃ root : L.K, L.complexEmbedding root = balancedCopyScale n

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The letters of the three pieces: `V`, `V^v` and `b`. -/
def supportBase (b : Fin R.letters) : Fin 3 → Fin (R.letters + 2) := ![wire, wireDual, wemb b]

/-- The support piece over `V`. -/
abbrev supportPieceJ : Fin 3 := 0

/-- The support piece over `V^v`. -/
abbrev supportPieceI : Fin 3 := 1

/-- The piece over `b`. -/
abbrev supportPieceB : Fin 3 := 2

variable (laws : R.Laws) {W : R.WireLetters} (hW : W.Laws)

namespace FusedCoordsAt

variable {laws hW} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

/-- **The compression of `ψ_j` by the neutral projections** (Section 15): `P_b ψ_j P_j`. -/
def psiRComp (P : (R.adjoinWire W).LetterProjections (supportBase b))
    (pD : (R.adjoinWire W).OMap ([wire, wireDual] ++ [wireDual]) ([wireDual] ++ [wire, wireDual])) :
    (R.adjoinWire W).OMap [wire, wireDual] [wemb b, wemb (R.dual b)] :=
  ocomp (adjoinWire_laws laws hW) (P supportPieceB) (ocomp (adjoinWire_laws laws hW) (F.psiR pD) (P supportPieceJ))

/-- **The compression of `ψ_i` by the neutral projections** (Section 15): `P_b ψ_i P_i`. -/
def psiLComp (P : (R.adjoinWire W).LetterProjections (supportBase b)) :
    (R.adjoinWire W).OMap [wireDual, wire] [wemb b, wemb (R.dual b)] :=
  ocomp (adjoinWire_laws laws hW) (P supportPieceB) (ocomp (adjoinWire_laws laws hW) F.psiL (P supportPieceI))

end FusedCoordsAt

/-- **The inputs of the support generators at a selected piece over `b`**: the neutral projections `P` of the three
pieces (the grade projections, Lemma 15.17) with the laws of a grade projection; the passages of the pieces
past every letter of `R⁺`, those of the support piece over `V` past `V` and `V^v` being the support passages of its
neutral range; the multiplicities `m_x ≤ q` of the blocks; the fibre values; and the laws of the compressions
`P_b ψ_j P_j`, `P_b ψ_i P_i` of the inclusions of the fused wire letters (Lemma 15.17): both are multiplicative
between the compressed letter algebras, carry the compressed units of their pieces to the compressed unit of the piece
over `b`, and have images commuting through the cable of the support passages. -/
structure SupportGensInput {b : Fin R.letters} (F : FusedCoordsAt laws W hW b) (q : ℕ) where
  /-- The neutral projections of the three pieces. -/
  P : (R.adjoinWire W).LetterProjections (supportBase b)
  P_bimod : ∀ a, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (P a)
  P_idem : ∀ a, ocomp (adjoinWire_laws laws hW) (P a) (P a) = P a
  P_adj : ∀ a, oadj (adjoinWire_laws laws hW) (P a) = P a
  P_mul : ∀ a, ocomp (adjoinWire_laws laws hW) (projWord (adjoinWire_laws laws hW) P [a])
      (ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a)
        (projWord (adjoinWire_laws laws hW) P [a, a])) =
    ocomp (adjoinWire_laws laws hW) (letterMul (adjoinWire_laws laws hW) a) (projWord (adjoinWire_laws laws hW) P [a, a])
  P_copair : ∀ a, ocomp (adjoinWire_laws laws hW)
      (otensor (adjoinWire_laws laws hW) (P a) (oid (adjoinWire_laws laws hW) [supportBase b a,
        (R.adjoinWire W).dual (supportBase b a)]))
      (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
        (letterMul (adjoinWire_laws laws hW) (base := supportBase b) a)) (ocup (adjoinWire_laws laws hW)
          (supportBase b a))) =
    ocomp (adjoinWire_laws laws hW)
      (otensor (adjoinWire_laws laws hW) (oid (adjoinWire_laws laws hW) [supportBase b a,
        (R.adjoinWire W).dual (supportBase b a)]) (P a))
      (ocomp (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW)
        (letterMul (adjoinWire_laws laws hW) (base := supportBase b) a)) (ocup (adjoinWire_laws laws hW)
          (supportBase b a)))
  /-- The support passages of the neutral range of the piece over `V`. -/
  SP : SupportPassages (laws := laws) hW (P supportPieceJ)
  /-- The passages of the three pieces past every letter. -/
  pass : (R.adjoinWire W).Passages (supportBase b)
  pass_bimod : ∀ a c, (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (pass a c)
  pass_wire : HEq (pass supportPieceJ wire) SP.pV
  pass_wireDual : HEq (pass supportPieceJ wireDual) SP.pD
  /-- The multiplicities of the blocks in the wire. -/
  mj : ℕ
  mi : ℕ
  mj_pos : 0 < mj
  mi_pos : 0 < mi
  mj_le : mj ≤ q
  mi_le : mi ≤ q
  /-- The compressed maps are multiplicative between the compressed letter algebras. -/
  mulR : FusedCoords.MapMul laws hW (P supportPieceJ) (P supportPieceB) (F.psiRComp P SP.pD)
  mulL : FusedCoords.MapMul laws hW (P supportPieceI) (P supportPieceB) (F.psiLComp P)
  /-- The compressed maps carry the compressed units of their pieces to the compressed unit of the piece over `b`. -/
  unitR : FusedCoords.MapUnit laws hW (P supportPieceJ) (P supportPieceB) (F.psiRComp P SP.pD)
  unitL : FusedCoords.MapUnit laws hW (P supportPieceI) (P supportPieceB) (F.psiLComp P)
  /-- The images of the compressed maps commute through the cable of the support passages. -/
  cross : FusedCoords.MapCross laws hW (P supportPieceJ) (P supportPieceI) (P supportPieceB) (F.psiRComp P SP.pD)
    (F.psiLComp P) (wireCable (laws := laws) hW SP.pV SP.pD)
  /-- The fibre data. -/
  spin : Fin 3 → ℕ
  parity : Fin 3 → ℕ → ZMod 2
  wvalR : SiteMatrix ℂ (pieceSites spin parity) [supportPieceJ] [supportPieceB]
  wvalL : SiteMatrix ℂ (pieceSites spin parity) [supportPieceI] [supportPieceB]

namespace SupportGensInput

variable {laws hW} {b : Fin R.letters} {F : FusedCoordsAt laws W hW b} {q : ℕ} (S : SupportGensInput laws hW F q)
  (hroots : RootsUpTo L q)

/-- The scale of the support piece over `V`: a square root of `m_j` in the field. -/
def scaleJ : L.K := Classical.choose (hroots S.mj S.mj_le)

/-- The scale of the support piece over `V^v`: a square root of `m_i` in the field. -/
def scaleI : L.K := Classical.choose (hroots S.mi S.mi_le)

/-- The complex image of the scale of `J` is the balanced copy scale. -/
theorem scaleJ_emb : L.complexEmbedding (S.scaleJ hroots) = balancedCopyScale S.mj :=
  Classical.choose_spec (hroots S.mj S.mj_le)

/-- The complex image of the scale of `I` is the balanced copy scale. -/
theorem scaleI_emb : L.complexEmbedding (S.scaleI hroots) = balancedCopyScale S.mi :=
  Classical.choose_spec (hroots S.mi S.mi_le)

/-- A root of a positive natural number is nonzero. -/
theorem root_ne_zero {x : L.K} {m : ℕ} (hm : 0 < m) (hx : L.complexEmbedding x = balancedCopyScale m) : x ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hx
  have hpos : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have h1 : ((Real.sqrt (m : ℝ) : ℝ) : ℂ) = 0 := hx.symm
  exact hpos.ne' (by exact_mod_cast h1)

include laws in
/-- A root of a natural number is fixed by the conjugation of the datum. -/
theorem root_conj {x : L.K} {m : ℕ} (hx : L.complexEmbedding x = balancedCopyScale m) : R.conj x = x := by
  apply L.complexEmbedding.injective
  rw [laws.conj_embedding, hx]
  exact Complex.conj_ofReal _

/-- The sources of the two further generators. -/
def src : Bool → List (Fin 3)
  | false => [supportPieceJ]
  | true => [supportPieceI]

/-- **The generators of the support letters at a selected piece over `b`**: the three pieces with the neutral
projections `P_x` as grade projections, the given passages, and the compressions `P_b ψ_j P_j`, `P_b ψ_i P_i` of the
inclusions of the fused wire letters, multiplied by the scales of the support pieces; the scales are `s_j`, `s_i` and
one. -/
def gens : VGens (R.adjoinWire W) where
  pieces := 3
  base := supportBase b
  spin := S.spin
  parity := S.parity
  proj := S.P
  pass := S.pass
  idx := Bool
  src := src
  tgt := fun _ => [supportPieceB]
  val := fun k => match k with
    | false => S.scaleJ hroots • F.psiRComp S.P S.SP.pD
    | true => S.scaleI hroots • F.psiLComp S.P
  wval := fun k => match k with
    | false => S.wvalR
    | true => S.wvalL
  scale := ![S.scaleJ hroots, S.scaleI hroots, 1]

/-- A compression `P_y ψ Q_x` by idempotents is fixed by the compression. -/
theorem ocomp_compress_idem {u v : List (Fin (R.letters + 2))} (Py : (R.adjoinWire W).OMap v v)
    (Qx : (R.adjoinWire W).OMap u u) (ψ : (R.adjoinWire W).OMap u v)
    (hP : ocomp (adjoinWire_laws laws hW) Py Py = Py) (hQ : ocomp (adjoinWire_laws laws hW) Qx Qx = Qx) :
    ocomp (adjoinWire_laws laws hW) Py (ocomp (adjoinWire_laws laws hW)
      (ocomp (adjoinWire_laws laws hW) Py (ocomp (adjoinWire_laws laws hW) ψ Qx)) Qx) =
      ocomp (adjoinWire_laws laws hW) Py (ocomp (adjoinWire_laws laws hW) ψ Qx) := by
  rw [← ocomp_assoc (adjoinWire_laws laws hW) Py (ocomp (adjoinWire_laws laws hW) ψ Qx) Qx,
    ← ocomp_assoc (adjoinWire_laws laws hW) ψ Qx Qx, hQ, ocomp_assoc (adjoinWire_laws laws hW) Py Py, hP]

/-- `P_b ψ_j P_j` is compressed by the grade projections of its pieces. -/
theorem compress_psiR : compress (adjoinWire_laws laws hW) (U := [supportPieceJ]) (V := [supportPieceB]) S.P
    (F.psiRComp S.P S.SP.pD) = F.psiRComp S.P S.SP.pD := by
  unfold compress
  rw [projWord_letter S.P supportPieceB (S.P_bimod supportPieceB),
    projWord_letter S.P supportPieceJ (S.P_bimod supportPieceJ)]
  exact ocomp_compress_idem (laws := laws) (hW := hW) _ _ _ (S.P_idem supportPieceB) (S.P_idem supportPieceJ)

/-- `P_b ψ_i P_i` is compressed by the grade projections of its pieces. -/
theorem compress_psiL : compress (adjoinWire_laws laws hW) (U := [supportPieceI]) (V := [supportPieceB]) S.P
    (F.psiLComp S.P) = F.psiLComp S.P := by
  unfold compress
  rw [projWord_letter S.P supportPieceB (S.P_bimod supportPieceB),
    projWord_letter S.P supportPieceI (S.P_bimod supportPieceI)]
  exact ocomp_compress_idem (laws := laws) (hW := hW) _ _ _ (S.P_idem supportPieceB) (S.P_idem supportPieceI)

/-- `P_b ψ_j P_j` is a bimodule map. -/
theorem obimod_psiRComp : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (F.psiRComp S.P S.SP.pD) :=
  obimod_ocomp (S.P_bimod supportPieceB) (obimod_ocomp (F.obimod_psiR S.SP) (S.P_bimod supportPieceJ))

/-- `P_b ψ_i P_i` is a bimodule map. -/
theorem obimod_psiLComp : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (F.psiLComp S.P) :=
  obimod_ocomp (S.P_bimod supportPieceB) (obimod_ocomp F.obimod_psiL (S.P_bimod supportPieceI))

/-- **The laws of the support generators.** -/
theorem gens_laws : (S.gens hroots).Laws (adjoinWire_laws laws hW) where
  proj_bimod := S.P_bimod
  proj_idem := S.P_idem
  proj_adj := S.P_adj
  proj_mul := S.P_mul
  proj_copair := S.P_copair
  pass_bimod := S.pass_bimod
  val_bimod k := match k with
    | false => obimod_smul _ S.obimod_psiRComp
    | true => obimod_smul _ S.obimod_psiLComp
  val_compressed k := match k with
    | false => (compress_smul (U := [supportPieceJ]) (V := [supportPieceB]) S.P (S.scaleJ hroots)
        (F.psiRComp S.P S.SP.pD)).trans (congrArg (S.scaleJ hroots • ·) S.compress_psiR)
    | true => (compress_smul (U := [supportPieceI]) (V := [supportPieceB]) S.P (S.scaleI hroots)
        (F.psiLComp S.P)).trans (congrArg (S.scaleI hroots • ·) S.compress_psiL)
  scale_ne a := by
    fin_cases a
    · exact root_ne_zero S.mj_pos (S.scaleJ_emb hroots)
    · exact root_ne_zero S.mi_pos (S.scaleI_emb hroots)
    · exact one_ne_zero
  scale_conj a := by
    fin_cases a
    · exact root_conj (laws := laws) (S.scaleJ_emb hroots)
    · exact root_conj (laws := laws) (S.scaleI_emb hroots)
    · exact map_one _

/-! ## The data of the letter-supports theorem -/

end SupportGensInput

end SymPlGH.Evaluation.Odd.Record
