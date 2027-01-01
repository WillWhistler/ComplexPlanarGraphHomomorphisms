module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtTables

/-!
# The facts of the segment of the word tables from the readings of the letters

Lemmas 14.36 and 14.37, with the quotient lemma of Lemma 12.4.

At a word subdivision of a core, every letter of its word is read twice in the segment of the descriptors: at its far
reader and at its dual reader, each a read descriptor whose values are those of a shape and whose label is the code of
the value `([c], 0, [])` of the code `c` of the reader among the codes of the visit (`CoreStripPlaces`). The fibres of
these readings are definitions of the fibres of the readings of the three segments (`coreStrip_fibre`), and the
diagonal of the subdivision, the agreement of the codes of the far and the dual readers, is the agreement of the labels
of the readings (`coreStrip_label_eq_iff`). With them the facts of the segment of the word tables at the key of the
subdivision follow (`coreWtKeyFacts_of_readings`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Places

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val) (D : (Fin N → Fin q) → Prop)
  (localL stripL leafL : ℕ → Bool) (nC : ℕ) (carries : Fin S.coupons → Bool) {Kmax Omax : ℕ}

/-- **The code of a reader of a visit**: the code at its place among the codes of the visit, the code of the label `1`
past them. -/
def stripCode (w : CoreVisit.Of Wk) (i : ℕ) (z : Fin N → Fin q) : Fin d := (w.row.y z).getD i (Wk.code 1)

/-- **The places of the readings of the letters of the word subdivisions** among the read descriptors: at every
reached word subdivision and every letter of its word, the read descriptors at the places `posS off k false` and
`posS off k true` (`off` the offset of the subdivision) have the codes of the values of the shape `ξS` and read, on
the domain, the code of the value of the code of the far and of the dual reader of the letter. -/
structure CoreStripPlaces {Δ : Type} (readL : List Δ) (valsR : Δ → List (Fin r)) (labR : Δ → (Fin N → Fin q) → Fin r)
    (ξS : CoreShape Kmax Omax) (posS : ℕ → ℕ → Bool → ℕ) (stripLen : CoreVisit.Of Wk → ℕ)
    (farIdx dualIdx : CoreVisit.Of Wk → ℕ → ℕ) (p₀ : CoreVisit.Of Wk × ℕ × ℕ) : Prop where
  hpos : ∀ w tv st f g, CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ k < stripLen w,
    ∃ dF dG, readL[posS w.row.off k false]? = some dF ∧ readL[posS w.row.off k true]? = some dG ∧
      valsR dF = shapeCodes readers d r ξS ∧ valsR dG = shapeCodes readers d r ξS ∧
      ∀ z, D z → (labR dF z : ℕ) = valueCode readers d ξS ([stripCode Wk w (farIdx w k) z], 0, []) ∧
        (labR dG z : ℕ) = valueCode readers d ξS ([stripCode Wk w (dualIdx w k) z], 0, [])

end Places

section Fibres

variable {n : ℕ} {readers : Fin n → ℕ} {d : ℕ}
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} (W F : LabelSegment bits q r arity)
  (Kd : DescLabels bits q r arity eΔ eΘ) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context)
  {Kmax Omax : ℕ} (ξS : CoreShape Kmax Omax)

/-- **The fibre of the value at `j` of a reading of a letter** (Section 12): among the definitions of a fold
starting with the fibres of the readings of the three segments, the fibre of the `j`-th value of a read descriptor whose
values are the codes of a shape is the domain where its label is the `j`-th code. -/
theorem coreStrip_fibre {pre : FoldDefs r} (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    (hcount : shapeCount readers d ξS ≤ r) {p : ℕ} {dsc : Δ} (hdsc : (Kd.readP.run x)[p]? = some dsc)
    (hvals : Kd.valsProgram.run dsc = shapeCodes readers d r ξS) (v : ℕ → Fin r)
    (hv : ∀ j < shapeCount readers d ξS, (v j : ℕ) = j) {j : ℕ} (hj : j < shapeCount readers d ξS)
    (z : Fin (arity x) → Fin q) :
    FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre
        ((secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take p) + j) z ↔
      D x z ∧ Kd.labR x dsc z = v j := by
  obtain ⟨rest, hrest⟩ := hpre
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hdsc
  have hk : j < (Kd.valsProgram.run (Kd.readP.run x)[p]).length := by
    rw [hget, hvals, length_shapeCodes readers d hcount]
    exact hj
  have hlt : (secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take p) + j <
      (fibreDefs id (labelsRds W Kd.segment F x)).length := by
    have hK : p < (Kd.segment.rdsProgram.run x).length := by
      rw [Kd.segment_rdsP_run, List.length_mapIdx]
      exact hi
    have hK2 : j < ((Kd.segment.rdsProgram.run x)[p]).2.length := by
      simp only [Kd.segment_rdsP_run, List.getElem_mapIdx]
      exact hk
    have h1 := add_valueCount_take_lt (Kd.segment.rdsProgram.run x) ((secondFibreBaseProgram W).run x) hK hK2
    have h2 := secondFibreBase_add_valueCount_le W F x Kd.segment
    omega
  have hcode : (Kd.valsProgram.run (Kd.readP.run x)[p])[j] = v j := by
    apply Fin.ext
    have e : ∀ (l : List (Fin r)), l = shapeCodes readers d r ξS → ∀ hk' : j < l.length, (l[j] : ℕ) = j := by
      rintro l rfl hk'
      exact val_getElem_shapeCodes readers d hcount hk'
    rw [e _ (by rw [hget, hvals]) hk, hv j hj]
  rw [← hrest, foldRel_append_of_lt (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) _ rest hlt,
    ← Kd.fibreIdx_read W F x hi j, Kd.rel_fibre_read W F D x _ hi hk z, hcode, hget]

/-- **The labels of the readings of two codes agree exactly when the codes agree**, the values of the codes lying in
the values of the shape. -/
theorem coreStrip_label_eq_iff {dF dG : Δ} {z : Fin (arity x) → Fin q} {c c' : Fin d}
    (hF : (Kd.labR x dF z : ℕ) = valueCode readers d ξS ([c], 0, []))
    (hG : (Kd.labR x dG z : ℕ) = valueCode readers d ξS ([c'], 0, []))
    (hmem : ∀ c₀ : Fin d, (([c₀], 0, []) : CoreValue readers d) ∈ shapeValues readers d ξS) :
    Kd.labR x dF z = Kd.labR x dG z ↔ c = c' := by
  constructor
  · intro h
    have e := valueCode_inj readers d (hmem c) (hF.symm.trans ((congrArg Fin.val h).trans hG))
    exact (List.cons.inj (Prod.mk.inj e).1).1
  · rintro rfl
    exact Fin.ext (hF.trans hG.symm)

end Fibres

section Facts

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {T : LiftedLetters R n H} (VC : WordClasses T M)
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} (W F : LabelSegment bits q r arity)
  (Kd : DescLabels bits q r arity eΔ eΘ) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context)
  (Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q)) (ok : H → Fin M.blocks → Prop)
  {Kmax Omax : ℕ} (ξS : CoreShape Kmax Omax) (pre : FoldDefs r)
  {κ : Type} (mW nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ) (keys : List κ) (b : ℕ)
  (tOf : Fin M.blocks → Fin VC.classes → ℕ)
  (colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks))
  (dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop)

/-- **The facts of the segment at the key of a word subdivision from the readings of its letters**
(Section 12): when the fibres of the key are those of the read descriptors of the far and the dual readers of the
letters, whose labels are the codes of the values of the codes of the readers, the diagonal is the agreement of these
codes on the domain, and the table of a column and a class holds as the word table of the subdivision. -/
theorem coreWtKeyFacts_of_readings (hpre : fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    (hb₀ : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ b) (hcount : shapeCount readers d ξS ≤ r)
    (hmem : ∀ c₀ : Fin d, (([c₀], 0, []) : CoreValue readers d) ∈ shapeValues readers d ξS)
    (v : ℕ → Fin r) (hv : ∀ j < shapeCount readers d ξS, (v j : ℕ) = j)
    (w : CoreVisit.Of Wk) (f g : CExpr S) (i : ℕ) (hi : i < keys.length)
    (posF posG : ℕ → ℕ) (dF dG : ℕ → Δ) (cF cG : ℕ → (Fin (arity x) → Fin q) → Fin d)
    (hread : ∀ k < mOf keys[i], (Kd.readP.run x)[posF k]? = some (dF k) ∧ (Kd.readP.run x)[posG k]? = some (dG k) ∧
      Kd.valsProgram.run (dF k) = shapeCodes readers d r ξS ∧ Kd.valsProgram.run (dG k) = shapeCodes readers d r ξS ∧
      ∀ z, D x z → (Kd.labR x (dF k) z : ℕ) = valueCode readers d ξS ([cF k z], 0, []) ∧
        (Kd.labR x (dG k) z : ℕ) = valueCode readers d ξS ([cG k z], 0, []))
    (hbF : ∀ k < mOf keys[i], bF keys[i] k = (secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take
      (posF k)))
    (hbG : ∀ k < mOf keys[i], bG keys[i] k = (secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take
      (posG k)))
    (hm : mOf keys[i] ≤ mW) (htab : ∀ t < nt, tab keys[i] t < b)
    (hdg : ∀ z, D x z → (dg w z ↔ ∀ k < mOf keys[i], cF k z = cG k z))
    (hrel : ∀ col K z, FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre (tab keys[i] (tOf col K)) z ↔
      ok w.row.ρ col ∧ D x z ∧
        (colMap w z col).bind (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ) = some K) :
    CoreWtKeyFacts VC Wk ok (D x) (labelsLab W Kd.segment F x) pre mW (shapeCount readers d ξS) nt mOf bF bG tab
      keys b tOf colMap dg w f g i hi (fun k z => Kd.labR x (dF k) z) (fun k z => Kd.labR x (dG k) z) v := by
  have hlt : ∀ {p : ℕ} {dsc : Δ}, (Kd.readP.run x)[p]? = some dsc → Kd.valsProgram.run dsc = shapeCodes readers d r ξS →
      ∀ j < shapeCount readers d ξS,
        (secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take p) + j < b := by
    intro p dsc hdsc hvals j hj
    obtain ⟨hp, hget⟩ := List.getElem?_eq_some_iff.mp hdsc
    have hK : p < (Kd.segment.rdsProgram.run x).length := by
      rw [Kd.segment_rdsP_run, List.length_mapIdx]
      exact hp
    have hK2 : j < ((Kd.segment.rdsProgram.run x)[p]).2.length := by
      simp only [Kd.segment_rdsP_run, List.getElem_mapIdx]
      rw [hget, hvals, length_shapeCodes readers d hcount]
      exact hj
    have h1 := add_valueCount_take_lt (Kd.segment.rdsProgram.run x) ((secondFibreBaseProgram W).run x) hK hK2
    have h2 := secondFibreBase_add_valueCount_le W F x Kd.segment
    omega
  refine ⟨hm, htab, fun k hk j hj => ?_, fun k hk j hj z => ?_, fun k hk j hj z => ?_, fun k hk z hz => ?_,
    fun z hz => ?_, hrel⟩
  · obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hread k hk
    rw [hbF k hk, hbG k hk]
    exact ⟨hlt h₁ h₃ j hj, hlt h₂ h₄ j hj⟩
  · obtain ⟨h₁, -, h₃, -, -⟩ := hread k hk
    rw [hbF k hk]
    exact coreStrip_fibre W F Kd D x ξS hpre hcount h₁ h₃ v hv hj z
  · obtain ⟨-, h₂, -, h₄, -⟩ := hread k hk
    rw [hbG k hk]
    exact coreStrip_fibre W F Kd D x ξS hpre hcount h₂ h₄ v hv hj z
  · obtain ⟨-, -, -, -, hl⟩ := hread k hk
    refine ⟨valueCode readers d ξS ([cF k z], 0, []), valueCode_lt readers d (hmem _), Fin.ext ?_⟩
    rw [(hl z hz).1, hv _ (valueCode_lt readers d (hmem _))]
  · rw [hdg z hz]
    refine forall₂_congr fun k hk => ?_
    obtain ⟨-, -, -, -, hl⟩ := hread k hk
    exact (coreStrip_label_eq_iff Kd x ξS (hl z hz).1 (hl z hz).2 hmem).symm

end Facts

end SymPlGH.Evaluation.Odd.Record
