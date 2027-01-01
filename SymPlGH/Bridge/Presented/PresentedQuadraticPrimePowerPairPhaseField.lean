module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairPhaseUpdate

/-!
# Fixed-field phase of a two-generator Schur shift

The two canonical shift coefficients are applied successively using
the checked cyclic phase program. The intermediate cross pairing is
`B(v + k•x,y) = B(v,y) B(x,y)^k`. In particular the program retains
both normalized pivot phases and both binomial self-polarization
factors at even order.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Core
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerPairPhaseField := natBitEncoding
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseField.E {d : ℕ} (P : Presentation d) :=
  P.bitEncoding
open PresentedQuadraticPrimePowerPairPhaseField
noncomputable abbrev Four_presentedQuadraticPrimePowerPairPhaseField {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (E P)
    (prodBitEncoding (E P)
      (prodBitEncoding (E P) (E P)))
noncomputable abbrev PresentedQuadraticPrimePowerPairPhaseField.Fields {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Four_presentedQuadraticPrimePowerPairPhaseField P) (Four_presentedQuadraticPrimePowerPairPhaseField P)
noncomputable abbrev Input_presentedQuadraticPrimePowerPairPhaseField {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField) (Fields P)
abbrev GramKey :=
  (ℕ × (ℕ × (ℕ × ℕ))) × ℕ
abbrev PresentedQuadraticPrimePowerPairPhaseField.GramKeyEncoding :=
  prodBitEncoding
    (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField
      (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField))) N_presentedQuadraticPrimePowerPairPhaseField
noncomputable abbrev GramInput {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding GramKeyEncoding (Fields P)

/-- The exact field expression is two successive cyclic updates.
The field tuple is `(qx,qy,qv,bxx; byy,bxy,bvx,bvy)`. -/
def quadraticPairSchurPhaseValue
    {d : ℕ} (P : Presentation d)
    (k l : ℕ)
    (qx qy qv bxx byy bxy bvx bvy : P.K) : P.K :=
  quadraticSchurPhaseValue P l qy
    (quadraticSchurPhaseValue P k qx qv bxx bvx)
    byy (bvy * bxy ^ k)

/-- Paid fixed-field update of one shifted generator phase. The
modulus is fixed with the program, and both coefficient powers are
compiled into finite marker tables. -/
noncomputable def Presentation.quadraticPairSchurPhaseProgram
    {d : ℕ} (P : Presentation d) (modulus : ℕ) :
    Program
      ((ℕ × ℕ) ×
        ((P.K × (P.K × (P.K × P.K))) ×
          (P.K × (P.K × (P.K × P.K)))))
      P.K (Input_presentedQuadraticPrimePowerPairPhaseField P) (E P) := by
  let input := Input_presentedQuadraticPrimePowerPairPhaseField P
  let coeff : Program _ (ℕ × ℕ)
      input (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField) :=
    projectFirst (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField) (Fields P)
  let k : Program _ ℕ input N_presentedQuadraticPrimePowerPairPhaseField :=
    (projectFirst N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField).comp coeff
  let l : Program _ ℕ input N_presentedQuadraticPrimePowerPairPhaseField :=
    (projectSecond N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField).comp coeff
  let fields : Program _
      ((P.K × (P.K × (P.K × P.K))) ×
        (P.K × (P.K × (P.K × P.K))))
      input (Fields P) :=
    projectSecond (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField) (Fields P)
  let left : Program _ (P.K × (P.K × (P.K × P.K)))
      input (Four_presentedQuadraticPrimePowerPairPhaseField P) :=
    (projectFirst (Four_presentedQuadraticPrimePowerPairPhaseField P) (Four_presentedQuadraticPrimePowerPairPhaseField P)).comp fields
  let right : Program _ (P.K × (P.K × (P.K × P.K)))
      input (Four_presentedQuadraticPrimePowerPairPhaseField P) :=
    (projectSecond (Four_presentedQuadraticPrimePowerPairPhaseField P) (Four_presentedQuadraticPrimePowerPairPhaseField P)).comp fields
  let tailEncoding :=
    prodBitEncoding (E P) (prodBitEncoding (E P) (E P))
  let qx : Program _ P.K input (E P) :=
    (projectFirst (E P) tailEncoding).comp left
  let leftTail : Program _ (P.K × (P.K × P.K))
      input tailEncoding :=
    (projectSecond (E P) tailEncoding).comp left
  let qy : Program _ P.K input (E P) :=
    (projectFirst (E P)
      (prodBitEncoding (E P) (E P))).comp leftTail
  let qvBxx : Program _ (P.K × P.K)
      input (prodBitEncoding (E P) (E P)) :=
    (projectSecond (E P)
      (prodBitEncoding (E P) (E P))).comp leftTail
  let qv : Program _ P.K input (E P) :=
    (projectFirst (E P) (E P)).comp qvBxx
  let bxx : Program _ P.K input (E P) :=
    (projectSecond (E P) (E P)).comp qvBxx
  let byy : Program _ P.K input (E P) :=
    (projectFirst (E P) tailEncoding).comp right
  let rightTail : Program _ (P.K × (P.K × P.K))
      input tailEncoding :=
    (projectSecond (E P) tailEncoding).comp right
  let bxy : Program _ P.K input (E P) :=
    (projectFirst (E P)
      (prodBitEncoding (E P) (E P))).comp rightTail
  let bvxBvy : Program _ (P.K × P.K)
      input (prodBitEncoding (E P) (E P)) :=
    (projectSecond (E P)
      (prodBitEncoding (E P) (E P))).comp rightTail
  let bvx : Program _ P.K input (E P) :=
    (projectFirst (E P) (E P)).comp bvxBvy
  let bvy : Program _ P.K input (E P) :=
    (projectSecond (E P) (E P)).comp bvxBvy
  let markers : Program _ (List Unit)
      input (listBitEncoding unitBitEncoding) :=
    (fixedSchurPowerMarkersProgram modulus id).comp k
  let bxyPower : Program _ P.K input (E P) :=
    P.fieldPowerMarkersProgram.comp (bxy.fanout markers)
  let cross : Program _ P.K input (E P) :=
    P.multiplicationProgram.comp (bvy.fanout bxyPower)
  let firstPhase : Program _ P.K input (E P) :=
    (P.quadraticSchurPhaseProgram modulus).comp
      (k.fanout (qx.fanout (qv.fanout
        (bxx.fanout bvx))))
  exact (P.quadraticSchurPhaseProgram modulus).comp
    (l.fanout (qy.fanout (firstPhase.fanout
      (byy.fanout cross))))

/-- The pair Schur phase program computes the canonical phase. -/
theorem Presentation.quadraticPairSchurPhaseProgram_canonical
    {d : ℕ} (P : Presentation d)
    (modulus k l : ℕ)
    (qx qy qv bxx byy bxy bvx bvy : P.K)
    (hk : k < modulus) (hl : l < modulus) :
    (P.quadraticPairSchurPhaseProgram modulus).run
        ((k, l),
          ((qx, (qy, (qv, bxx))),
            (byy, (bxy, (bvx, bvy))))) =
      quadraticPairSchurPhaseValue P k l
        qx qy qv bxx byy bxy bvx bvy := by
  simp [Presentation.quadraticPairSchurPhaseProgram,
    P.quadraticSchurPhaseProgram_canonical,
    fixedSchurPowerMarkersProgram_canonical,
    quadraticPairSchurPhaseValue, hk, hl]

/-- The paid value embeds to the exact phase of the generator shifted
by both pivot coordinates. The printed table identifies all eight
field values with normalized phases and polarizations. -/
theorem Presentation.quadraticPairSchurPhaseProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (modulus k l : ℕ) (hk : k < modulus)
    (hl : l < modulus)
    (x y v : L)
    (qx qy qv bxx byy bxy bvx bvy : P.K)
    (hqx : embedding qx = phase x)
    (hqy : embedding qy = phase y)
    (hqv : embedding qv = phase v)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x)
    (hbyy : embedding byy =
      groupCopyPolarization L phase y y)
    (hbxy : embedding bxy =
      groupCopyPolarization L phase x y)
    (hbvx : embedding bvx =
      groupCopyPolarization L phase v x)
    (hbvy : embedding bvy =
      groupCopyPolarization L phase v y) :
    embedding
      ((P.quadraticPairSchurPhaseProgram modulus).run
        ((k, l),
          ((qx, (qy, (qv, bxx))),
            (byy, (bxy, (bvx, bvy)))))) =
      phase (v + k • x + l • y) := by
  have hfirst :
      embedding
        (quadraticSchurPhaseValue P k qx qv bxx bvx) =
      phase (v + k • x) := by
    have h := P.quadraticSchurPhaseProgram_embeds
      phase hphase embedding modulus k hk
      x v qx qv bxx bvx hqx hqv hbxx hbvx
    simpa [P.quadraticSchurPhaseProgram_canonical,
      hk] using h
  have hcross :
      embedding (bvy * bxy ^ k) =
        groupCopyPolarization L phase (v + k • x) y := by
    rw [map_mul, map_pow, hbvy, hbxy,
      hphase.polar_add_left,
      hphase.polar_nsmul_left]
  rw [P.quadraticPairSchurPhaseProgram_canonical
    modulus k l qx qy qv bxx byy bxy bvx bvy hk hl]
  unfold quadraticPairSchurPhaseValue
  have h := P.quadraticSchurPhaseProgram_embeds
    phase hphase embedding modulus l hl
    y (v + k • x) qy
    (quadraticSchurPhaseValue P k qx qv bxx bvx)
    byy (bvy * bxy ^ k)
    hqy hfirst hbyy hcross
  simpa [P.quadraticSchurPhaseProgram_canonical,
    hl, add_assoc] using h

/-- Read five canonical numeric Gram residues, compute both inverse
block shifts with the fixed table, and update one normalized phase
in the presented field. -/
noncomputable def Presentation.quadraticPairSchurPhaseFromGramProgram
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (GramKey ×
      ((P.K × (P.K × (P.K × P.K))) ×
        (P.K × (P.K × (P.K × P.K)))))
      P.K (GramInput P) (E P) := by
  let gram : Program _ GramKey
      (GramInput P) GramKeyEncoding :=
    projectFirst GramKeyEncoding (Fields P)
  let fields : Program _
      ((P.K × (P.K × (P.K × P.K))) ×
        (P.K × (P.K × (P.K × P.K))))
      (GramInput P) (Fields P) :=
    projectSecond GramKeyEncoding (Fields P)
  let shifts : Program _ (ℕ × ℕ)
      (GramInput P) (prodBitEncoding N_presentedQuadraticPrimePowerPairPhaseField N_presentedQuadraticPrimePowerPairPhaseField) :=
    (primePowerPairSchurShiftProgram
      p a hp ha).comp gram
  exact (P.quadraticPairSchurPhaseProgram (p ^ a)).comp
    (shifts.fanout fields)

/-- The pair Schur phase from Gram program computes the canonical phase. -/
theorem Presentation.quadraticPairSchurPhaseFromGramProgram_canonical
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d0 u v : ℕ)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d0 < p ^ a) (hu : u < p ^ a)
    (hv : v < p ^ a)
    (qx qy qv bxx byy bxy bvx bvy : P.K) :
    (P.quadraticPairSchurPhaseFromGramProgram
      p a hp ha).run
        (((b, (c, (d0, u))), v),
          ((qx, (qy, (qv, bxx))),
            (byy, (bxy, (bvx, bvy))))) =
      let shifts := primePowerPairSchurShiftValue
        p a hp ha b c d0 u v
      quadraticPairSchurPhaseValue P shifts.1 shifts.2
        qx qy qv bxx byy bxy bvx bvy := by
  change
    (P.quadraticPairSchurPhaseProgram (p ^ a)).run
      ((primePowerPairSchurShiftProgram p a hp ha).run
        ((b, (c, (d0, u))), v),
       ((qx, (qy, (qv, bxx))),
        (byy, (bxy, (bvx, bvy))))) = _
  rw [primePowerPairSchurShiftProgram_canonical
    p a hp ha b c d0 u v hb hc hd hu hv]
  have hshift := primePowerPairSchurShiftValue_lt
    p a hp ha b c d0 u v
  exact P.quadraticPairSchurPhaseProgram_canonical
    (p ^ a)
    (primePowerPairSchurShiftValue
      p a hp ha b c d0 u v).1
    (primePowerPairSchurShiftValue
      p a hp ha b c d0 u v).2
    qx qy qv bxx byy bxy bvx bvy
    hshift.1 hshift.2

/-- The pair Schur phase from Gram program embeds the group phase. -/
theorem Presentation.quadraticPairSchurPhaseFromGramProgram_embeds
    {d : ℕ} (P : Presentation d)
    {A : Type*} [AddCommGroup A]
    {L : AddSubgroup A} (phase : L → ℂ)
    (hphase : GroupCopyQuadraticPhase L phase)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d0 u v0 : ℕ)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d0 < p ^ a) (hu : u < p ^ a)
    (hv : v0 < p ^ a)
    (x y v : L)
    (qx qy qv bxx byy bxy bvx bvy : P.K)
    (hqx : embedding qx = phase x)
    (hqy : embedding qy = phase y)
    (hqv : embedding qv = phase v)
    (hbxx : embedding bxx =
      groupCopyPolarization L phase x x)
    (hbyy : embedding byy =
      groupCopyPolarization L phase y y)
    (hbxy : embedding bxy =
      groupCopyPolarization L phase x y)
    (hbvx : embedding bvx =
      groupCopyPolarization L phase v x)
    (hbvy : embedding bvy =
      groupCopyPolarization L phase v y) :
    embedding
      ((P.quadraticPairSchurPhaseFromGramProgram
        p a hp ha).run
          (((b, (c, (d0, u))), v0),
            ((qx, (qy, (qv, bxx))),
              (byy, (bxy, (bvx, bvy)))))) =
      let shifts := primePowerPairSchurShiftValue
        p a hp ha b c d0 u v0
      phase (v + shifts.1 • x + shifts.2 • y) := by
  rw [P.quadraticPairSchurPhaseFromGramProgram_canonical
    p a hp ha b c d0 u v0 hb hc hd hu hv
    qx qy qv bxx byy bxy bvx bvy]
  have h := P.quadraticPairSchurPhaseProgram_embeds
    phase hphase embedding (p ^ a)
    (primePowerPairSchurShiftValue
      p a hp ha b c d0 u v0).1
    (primePowerPairSchurShiftValue
      p a hp ha b c d0 u v0).2
    (primePowerPairSchurShiftValue_lt
      p a hp ha b c d0 u v0).1
    (primePowerPairSchurShiftValue_lt
      p a hp ha b c d0 u v0).2
    x y v qx qy qv bxx byy bxy bvx bvy
    hqx hqy hqv hbxx hbyy hbxy hbvx hbvy
  simpa [P.quadraticPairSchurPhaseProgram_canonical,
    (primePowerPairSchurShiftValue_lt
      p a hp ha b c d0 u v0).1,
    (primePowerPairSchurShiftValue_lt
      p a hp ha b c d0 u v0).2] using h

end SymPlGH.Statement
