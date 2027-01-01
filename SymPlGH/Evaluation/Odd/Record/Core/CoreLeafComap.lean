module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeafBlock
public import SymPlGH.Evaluation.Odd.Record.Core.CoreWalkComap
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadDomain
public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadBounds

/-!
# The data of the block of an island core read on another index of the tuples

Lemma 14.36 (the readings of the island cores on the tuples of the variables of the text, read on
the tuples of the record through the codes), Lemma 14.37, with the quotient lemma of Lemma 12.4.

The relations of a fold read through a map `φ` of the tuples are the relations of the fold at the domain, the base
relations and the labels precomposed with `φ` (`foldRels_comap`, `foldRel_comap`); they depend on the labels only on the
domain (`foldRels_congr_dom`, `foldRel_congr_dom`). The tables of the probe evaluator pass to the walk read through `φ`
(`CoreEvalTables.comap`). So the data of the block of an island core pass to the tuples of `Z'` through `φ`
(`CoreLeafData.comapW` at given word tables, `CoreLeafData.comap`): at the walk, the evaluator and the visit read
through `φ`, on a domain whose tuples are those whose images lie in the domain, at labels agreeing with the labels at
the images, with output classes, diagonals and column maps agreeing with those at the images, and with the native facts
of the pair test given on the tuples of `Z'`. A segment with the programs of the readings and of the numbers of labels
of a segment and one label (`LabelSegment.ofRuns`) is a segment on tuples of any arity with those programs, and the
labels of three segments agree at a tuple where the labels of the descriptors in the middle agree
(`DescLabels.lab_congr`, `labelsLab_congr_desc`). The data of the block give the identities of the nested fold of the
core (`CoreLeafData.segHyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs FoldDef DenotesAt FoldRel foldRels FoldDefRel FibreRel DefRel
  FramePieceRel)
open EvenProg (rootAt)

/-! ## The relations of a fold read through a map -/

section FoldComap

variable {n d r n' d' : ℕ} (dom : (Fin n → Fin d) → Prop) (base : ℕ → (Fin n → Fin d) → Prop)
  (lab : ℕ → (Fin n → Fin d) → Fin r) (φ : (Fin n' → Fin d') → Fin n → Fin d)

/-- An entry of a list of relations read through `φ` is the entry read through `φ`. -/
theorem getD_map_comap (acc : List ((Fin n → Fin d) → Prop)) (j : ℕ) :
    (acc.map fun R a => R (φ a)).getD j (fun _ => False) = fun a => (acc.getD j fun _ => False) (φ a) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases acc[j]? with _ | R <;> rfl

/-- **The relations of a fold read through `φ`** are the relations of the fold at the domain, the base relations and
the labels precomposed with `φ`. -/
theorem foldRels_comap (acc : List ((Fin n → Fin d) → Prop)) (defs : FoldDefs r) :
    foldRels (fun a => dom (φ a)) (fun b a => base b (φ a)) (fun ℓ a => lab ℓ (φ a)) (acc.map fun R a => R (φ a))
      defs = (foldRels dom base lab acc defs).map fun R a => R (φ a) := by
  induction defs generalizing acc with
  | nil => rfl
  | cons df defs ih =>
      have h : FoldDefRel (fun a => dom (φ a)) (fun b a => base b (φ a)) (fun ℓ a => lab ℓ (φ a))
          (acc.map fun R a => R (φ a)) df = fun a => FoldDefRel dom base lab acc df (φ a) := by
        funext a
        rcases df with ⟨pcs, _ | ref⟩
        · simp only [FoldDefRel, DefRel, FramePieceRel, getD_map_comap]
        · simp only [FoldDefRel, FibreRel, getD_map_comap]
      change foldRels _ _ _ ((acc.map fun R a => R (φ a)) ++ [FoldDefRel _ _ _ (acc.map fun R a => R (φ a)) df])
        defs = (foldRels dom base lab (acc ++ [FoldDefRel dom base lab acc df]) defs).map _
      rw [h, ← ih]
      simp only [List.map_append, List.map_cons, List.map_nil]

/-- **The relation of a definition of a fold read through `φ`.** -/
theorem foldRel_comap (defs : FoldDefs r) (i : ℕ) :
    FoldRel (fun a => dom (φ a)) (fun b a => base b (φ a)) (fun ℓ a => lab ℓ (φ a)) defs i =
      fun a => FoldRel dom base lab defs i (φ a) := by
  unfold FoldRel
  have h := foldRels_comap dom base lab φ [] defs
  simp only [List.map_nil] at h
  rw [h, getD_map_comap]

variable {dom} in
/-- **The relations of a fold lie in the domain** when the earlier relations do. -/
theorem foldRels_sub_dom (acc : List ((Fin n → Fin d) → Prop)) (hacc : ∀ R ∈ acc, ∀ z, R z → dom z)
    (defs : FoldDefs r) : ∀ R ∈ foldRels dom base lab acc defs, ∀ z, R z → dom z := by
  induction defs generalizing acc with
  | nil => exact hacc
  | cons df defs ih =>
      refine ih _ fun R hR z hz => ?_
      rcases List.mem_append.mp hR with hR | hR
      · exact hacc R hR z hz
      · rw [List.mem_singleton] at hR
        subst hR
        rcases df with ⟨pcs, _ | ref⟩
        · obtain ⟨pc, -, h, -⟩ := hz
          exact h
        · obtain ⟨h, -⟩ := hz
          rw [List.getD_eq_getElem?_getD] at h
          rcases hj : acc[ref.1]? with _ | R'
          · rw [hj] at h
            exact h.elim
          · rw [hj] at h
            exact hacc R' (List.mem_of_getElem? hj) z h

variable {dom} in
/-- **The relations of a fold depend on the labels only on the domain.** -/
theorem foldRels_congr_dom {lab' : ℕ → (Fin n → Fin d) → Fin r} (hlab : ∀ ℓ z, dom z → lab' ℓ z = lab ℓ z)
    (acc : List ((Fin n → Fin d) → Prop)) (hacc : ∀ R ∈ acc, ∀ z, R z → dom z) (defs : FoldDefs r) :
    foldRels dom base lab' acc defs = foldRels dom base lab acc defs := by
  induction defs generalizing acc with
  | nil => rfl
  | cons df defs ih =>
      have h : FoldDefRel dom base lab' acc df = FoldDefRel dom base lab acc df := by
        funext z
        rcases df with ⟨pcs, _ | ref⟩
        · rfl
        · simp only [FoldDefRel, FibreRel]
          apply propext
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [← hlab _ z]
            · exact h2
            · rw [List.getD_eq_getElem?_getD] at h1
              rcases hj : acc[ref.1]? with _ | R'
              · rw [hj] at h1
                exact h1.elim
              · rw [hj] at h1
                exact hacc R' (List.mem_of_getElem? hj) z h1
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [hlab _ z]
            · exact h2
            · rw [List.getD_eq_getElem?_getD] at h1
              rcases hj : acc[ref.1]? with _ | R'
              · rw [hj] at h1
                exact h1.elim
              · rw [hj] at h1
                exact hacc R' (List.mem_of_getElem? hj) z h1
      change foldRels dom base lab' (acc ++ [FoldDefRel dom base lab' acc df]) defs =
        foldRels dom base lab (acc ++ [FoldDefRel dom base lab acc df]) defs
      rw [h]
      apply ih
      intro R hR z hz
      rcases List.mem_append.mp hR with hR | hR
      · exact hacc R hR z hz
      · exact foldRels_sub_dom base lab acc hacc [df] R (by
          change R ∈ acc ++ [FoldDefRel dom base lab acc df]
          exact List.mem_append_right _ hR) z hz

variable {dom} in
/-- **The relation of a definition of a fold depends on the labels only on the domain.** -/
theorem foldRel_congr_dom {lab' : ℕ → (Fin n → Fin d) → Fin r} (hlab : ∀ ℓ z, dom z → lab' ℓ z = lab ℓ z)
    (defs : FoldDefs r) (i : ℕ) : FoldRel dom base lab' defs i = FoldRel dom base lab defs i := by
  unfold FoldRel
  rw [foldRels_congr_dom base lab hlab [] (fun _ h => absurd h List.not_mem_nil) defs]

end FoldComap

/-! ## The visits and the tables of the probe evaluator read through a map -/

section Visits

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z Z' : Type}
  (Wk : CoreWalk R S H d mv Z) (φ : Z' → Z)

/-- The second arm of a composite read through `φ` is the second arm read through `φ`. -/
theorem CoreVisit.comap_armCR (v : CoreVisit.Of Wk) (f g : CExpr S) :
    CoreVisit.armCR (Wk.comap φ) (CoreVisit.comap Wk φ v) f g = CoreVisit.comap Wk φ (CoreVisit.armCR Wk v f g) :=
  rfl

/-- The left arm of a tensor product read through `φ` is the left arm read through `φ`. -/
theorem CoreVisit.comap_armTL (v : CoreVisit.Of Wk) (f g : CExpr S) :
    CoreVisit.armTL (Wk.comap φ) (CoreVisit.comap Wk φ v) f g = CoreVisit.comap Wk φ (CoreVisit.armTL Wk v f g) :=
  rfl

/-- The right arm of a tensor product read through `φ` is the right arm read through `φ`. -/
theorem CoreVisit.comap_armTR (v : CoreVisit.Of Wk) (f g : CExpr S) :
    CoreVisit.armTR (Wk.comap φ) (CoreVisit.comap Wk φ v) f g = CoreVisit.comap Wk φ (CoreVisit.armTR Wk v f g) :=
  rfl

/-- **The child of a word subdivision read through `φ`** is the child read through `φ`. -/
theorem CoreVisit.comap_stripChild (v : CoreVisit.Of Wk) :
    CoreVisit.stripChild (Wk.comap φ) (CoreVisit.comap Wk φ v) = CoreVisit.comap Wk φ (CoreVisit.stripChild Wk v) := by
  have e : (CoreVisit.comap Wk φ v).row.node = v.row.node := rfl
  unfold CoreVisit.stripChild
  rw [e]
  split <;> rfl

end Visits

section Tables

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q N' q' : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {D : (Fin N → Fin q) → Prop}
  {closeL localL stripL leafL : ℕ → Bool} {turnsL turnsProgram : CExpr S → ℕ → H → (Fin N → Fin q) → List (Fin d)}
  {lhT : CExpr S → ℕ → H → H → CoreValue readers d → Ev.P.LEntry}
  {phT : CExpr S → ℕ → H → H → CoreValue readers d → Fin M.blocks → Ev.P.Entry}

/-- **The output classes of the blocks read through `φ`** at a family agreeing with the family at the images. -/
theorem CoreVisit.ocF_comap (φ : (Fin N' → Fin q') → Fin N → Fin q) {nC : ℕ}
    {oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → (Fin N → Fin q) → Prop}
    {oc' : CoreVisit.Of (Wk.comap φ) → Fin M.blocks → Fin nC → (Fin N' → Fin q') → Prop}
    (hoc : ∀ w col K a, oc' (CoreVisit.comap Wk φ w) col K a ↔ oc w col K (φ a)) (v : CoreVisit.Of Wk)
    (col : Fin M.blocks) (K : Fin nC) (a : Fin N' → Fin q') :
    CoreVisit.OcF (Wk.comap φ) localL stripL leafL oc' (CoreVisit.comap Wk φ v) col K a ↔
      CoreVisit.OcF Wk localL stripL leafL oc v col K (φ a) := by
  have e : (CoreVisit.comap Wk φ v).row.node = v.row.node := rfl
  unfold CoreVisit.OcF
  rw [e]
  split
  · exact Iff.rfl
  · exact hoc v col K a


/-- **The tables of the probe evaluator read through `φ`** (Lemma 14.37): on a domain whose tuples have
their images in the domain, at the turn tuples precomposed with `φ`. -/
theorem CoreEvalTables.comap (HE : CoreEvalTables Wk Ev D closeL localL stripL leafL turnsL turnsProgram lhT phT)
    (φ : (Fin N' → Fin q') → Fin N → Fin q) {D' : (Fin N' → Fin q') → Prop} (hD : ∀ a, D' a → D (φ a)) :
    CoreEvalTables (Wk.comap φ) (Ev.comap Wk φ) D' closeL localL stripL leafL
      (fun c off ρ a => turnsL c off ρ (φ a)) (fun c off ρ a => turnsProgram c off ρ (φ a)) lhT phT where
  hEvL := HE.hEvL
  hEvS := HE.hEvS
  hleaf := HE.hleaf
  hLH a ha c ys off ρ h s hc hy := HE.hLH (φ a) (hD a ha) c ys off ρ h s hc hy
  hPH a ha c ys off ρ h s sv col hk hy := HE.hPH (φ a) (hD a ha) c ys off ρ h s sv col hk hy

end Tables

/-! ## The data of the block of an island core read through a map -/

section Leaf

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Context : Type} {bits : BitEncoding Context} {q q' r : ℕ} {arity arity' : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ}

/-- **The readings of three segments depend on their programs of readings and of numbers of labels only.** -/
theorem labelsRds_congr_runs {W F : LabelSegment bits q r arity} {Kd : DescLabels bits q r arity eΔ eΘ}
    {W' F' : LabelSegment bits q' r arity'} {Kd' : DescLabels bits q' r arity' eΔ eΘ} {x : Context}
    (hWl : W'.lenP.run x = W.lenP.run x) (hWr : W'.rdsProgram.run x = W.rdsProgram.run x) (hFr : F'.rdsProgram.run x = F.rdsProgram.run x)
    (hKr : Kd'.readP.run x = Kd.readP.run x) (hKv : Kd'.valsProgram.run = Kd.valsProgram.run)
    (hKd : Kd'.dirP.run x = Kd.dirP.run x) :
    labelsRds W' Kd'.segment F' x = labelsRds W Kd.segment F x := by
  unfold labelsRds
  rw [hWl, hWr, hFr, DescLabels.segment_lenP_run, DescLabels.segment_lenP_run, DescLabels.segment_rdsP_run,
    DescLabels.segment_rdsP_run, hKr, hKv, hKd]

/-- **The labels of the descriptors agree at a tuple** when the read descriptors and the descriptors of the blocks are
the same and their labels agree there, at the labels of the segment of the descriptors. -/
theorem DescLabels.lab_congr {Kd Kd' : DescLabels bits q r arity eΔ eΘ} {x : Context}
    (hKr : Kd'.readP.run x = Kd.readP.run x) (hKd : Kd'.dirP.run x = Kd.dirP.run x) {a : Fin (arity x) → Fin q}
    (hR : ∀ dsc, Kd'.labR x dsc a = Kd.labR x dsc a) (hD : ∀ t, Kd'.labD x t a = Kd.labD x t a) {ℓ : ℕ}
    (hℓ : ℓ < (Kd.readP.run x).length + (Kd.dirP.run x).length) : Kd'.lab x ℓ a = Kd.lab x ℓ a := by
  unfold DescLabels.lab
  rw [hKr, hKd]
  split
  · rename_i h
    rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
    exact hR _
  · rename_i h
    have h' : ℓ - (Kd.readP.run x).length < (Kd.dirP.run x).length := by omega
    rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ h']
    exact hD _

/-- **The labels of three segments at agreeing segments of descriptors in the middle** agree at a tuple. -/
theorem labelsLab_congr_desc (W F : LabelSegment bits q r arity) {Kd Kd' : DescLabels bits q r arity eΔ eΘ}
    {x : Context} (hKr : Kd'.readP.run x = Kd.readP.run x) (hKd : Kd'.dirP.run x = Kd.dirP.run x)
    {a : Fin (arity x) → Fin q} (hR : ∀ dsc, Kd'.labR x dsc a = Kd.labR x dsc a)
    (hD : ∀ t, Kd'.labD x t a = Kd.labD x t a) (ℓ : ℕ) :
    labelsLab W Kd'.segment F x ℓ a = labelsLab W Kd.segment F x ℓ a := by
  unfold labelsLab
  rw [DescLabels.segment_lenP_run, DescLabels.segment_lenP_run, hKr, hKd]
  split
  · rfl
  · split
    · rename_i h₁ h₂
      exact DescLabels.lab_congr hKr hKd hR hD (by omega)
    · rfl

/-- **The data of the block of an island core read on the tuples of `Z'` through `φ`, at given word tables**
(Lemmas 14.36 and 14.37): the walk, the evaluator and the visit of the core read through `φ` (`CoreWalk.comap`,
`CoreEval.comap`, `CoreVisit.comap`), on a domain `D'` whose tuples are those with their images in the domain, at
segments of labels with the programs of the readings and of the numbers of labels of the segments, the read
descriptors,
their values and the descriptors of the blocks, the labels of the descriptors agreeing on `D'` with the labels at the
images; the output classes agree with those at the images, the support and the output classes of the node are those at
the images, and the native facts of the pair test and the word tables are given on `D'` (they are facts of the
operation
and of the labels of the fold on the tuples). -/
def CoreLeafData.comapW {W F : LabelSegment bits q r arity} {Kd : DescLabels bits q r arity eΔ eΘ}
    {D : (x : Context) → (Fin (arity x) → Fin q) → Prop} {x : Context} {pre : FoldDefs r} {nC : ℕ}
    {sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop} {ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop}
    {blk : FoldDefs r}
    (Dt : CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W F Kd D x pre nC sv ov blk)
    (W' F' : LabelSegment bits q' r arity') (Kd' : DescLabels bits q' r arity' eΔ eΘ)
    (D' : (x : Context) → (Fin (arity' x) → Fin q') → Prop) (sv' : Fin M.blocks → (Fin (arity' x) → Fin q') → Prop)
    (ov' : Fin M.blocks → Fin nC → (Fin (arity' x) → Fin q') → Prop)
    (φ : (Fin (arity' x) → Fin q') → Fin (arity x) → Fin q) (hD : ∀ a, D' x a ↔ D x (φ a))
    (hWl : W'.lenP.run x = W.lenP.run x) (hWr : W'.rdsProgram.run x = W.rdsProgram.run x) (hFr : F'.rdsProgram.run x = F.rdsProgram.run x)
    (hKr : Kd'.readP.run x = Kd.readP.run x) (hKv : Kd'.valsProgram.run = Kd.valsProgram.run)
    (hKd : Kd'.dirP.run x = Kd.dirP.run x)
    (hlabR : ∀ dsc a, D' x a → Kd'.labR x dsc a = Kd.labR x dsc (φ a))
    (hlabD : ∀ t a, D' x a → Kd'.labD x t a = Kd.labD x t (φ a))
    (oc' : CoreVisit.Of (Dt.Wk.comap φ) → Fin M.blocks → Fin nC → (Fin (arity' x) → Fin q') → Prop)
    (hoc : ∀ w col K a, oc' (CoreVisit.comap Dt.Wk φ w) col K a ↔ Dt.oc w col K (φ a))
    (colMap' : CoreVisit.Of (Dt.Wk.comap φ) → (Fin (arity' x) → Fin q') → Fin M.blocks → Option (Fin M.blocks))
    (dg' : CoreVisit.Of (Dt.Wk.comap φ) → (Fin (arity' x) → Fin q') → Prop)
    (op' : Fin q' → Fin q' → Fin q' → Fin q')
    (Hn' : CoreNative (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.ok (D' x) Dt.localL Dt.stripL Dt.leafL Dt.carries op'
      Dt.cls colMap' dg' (CoreVisit.armCR (Dt.Wk.comap φ) (CoreVisit.comap Dt.Wk φ Dt.v) (.table Dt.l Dt.s Dt.t)
        Dt.U))
    (HW' : CoreSegWordTables (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.ok (D' x) Dt.localL Dt.stripL Dt.leafL nC
      Dt.carries oc' (FoldRel (D' x) (fun _ _ => False) (labelsLab W' Kd'.segment F' x) pre) Dt.Lb Dt.idIdx Dt.wtIdx
      Dt.repB Dt.cls colMap' dg' (CoreVisit.armCR (Dt.Wk.comap φ) (CoreVisit.comap Dt.Wk φ Dt.v)
        (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β))
    (hsv : ∀ col a, sv' col a ↔ sv col (φ a)) (hov : ∀ col K a, ov' col K a ↔ ov col K (φ a)) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W' F' Kd' D' x pre nC sv' ov' blk := by
  have hRds : labelsRds W' Kd'.segment F' x = labelsRds W Kd.segment F x :=
    labelsRds_congr_runs hWl hWr hFr hKr hKv hKd
  have hSB : (secondFibreBaseProgram W').run x = (secondFibreBaseProgram W).run x := by
    rw [secondFibreBaseProgram_run, secondFibreBaseProgram_run, hWr]
  have hKS : Kd'.segment.rdsProgram.run x = Kd.segment.rdsProgram.run x := by
    rw [DescLabels.segment_rdsP_run, DescLabels.segment_rdsP_run, hKr, hKv]
  have hreach' : ∀ {w' tv st}, CoreReachedAt (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.leafL nC Dt.carries
      (CoreVisit.armCR (Dt.Wk.comap φ) (CoreVisit.comap Dt.Wk φ Dt.v) (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β)
      (w', tv, st) → ∃ w, CoreReachedAt Dt.Wk Dt.Ev Dt.leafL nC Dt.carries
        (CoreVisit.armCR Dt.Wk Dt.v (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β) (w, tv, st) ∧
        w' = CoreVisit.comap Dt.Wk φ w := by
    intro w' tv st h
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ := CoreReachedAt.exists_comap Dt.Wk Dt.Ev φ Dt.leafL nC Dt.carries
      (p₀ := (CoreVisit.armCR Dt.Wk Dt.v (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β)) h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨w, hp, rfl⟩
  have hlenW := length_walkRels Dt.carries (isLeafC Dt.leafL) (CoreVisit.armCL Dt.Wk) (CoreVisit.armCR Dt.Wk)
    (CoreVisit.armTL Dt.Wk) (CoreVisit.armTR Dt.Wk) M.blocks (coreDirN Dt.Ev.P) nC
    (CoreVisit.NzF Dt.Wk Dt.Ev Dt.ok (D x) Dt.localL Dt.stripL Dt.leafL)
    (CoreVisit.DrF Dt.Wk Dt.Ev Dt.ok (D x) Dt.localL Dt.stripL Dt.leafL)
    (CoreVisit.OcF Dt.Wk Dt.localL Dt.stripL Dt.leafL Dt.oc) Dt.U
    (CoreVisit.armCR Dt.Wk Dt.v (.table Dt.l Dt.s Dt.t) Dt.U)
  have hlenW' := length_walkRels Dt.carries (isLeafC Dt.leafL) (CoreVisit.armCL (Dt.Wk.comap φ))
    (CoreVisit.armCR (Dt.Wk.comap φ)) (CoreVisit.armTL (Dt.Wk.comap φ)) (CoreVisit.armTR (Dt.Wk.comap φ)) M.blocks
    (coreDirN (Dt.Ev.comap Dt.Wk φ).P) nC
    (CoreVisit.NzF (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.ok (D' x) Dt.localL Dt.stripL Dt.leafL)
    (CoreVisit.DrF (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.ok (D' x) Dt.localL Dt.stripL Dt.leafL)
    (CoreVisit.OcF (Dt.Wk.comap φ) Dt.localL Dt.stripL Dt.leafL oc') Dt.U
    (CoreVisit.armCR (Dt.Wk.comap φ) (CoreVisit.comap Dt.Wk φ Dt.v) (.table Dt.l Dt.s Dt.t) Dt.U)
  exact
  { hpre := by rw [hRds]; exact Dt.hpre
    Lb := Dt.Lb
    hLb := by rw [hRds]; exact Dt.hLb
    Wk := Dt.Wk.comap φ
    Ev := Dt.Ev.comap Dt.Wk φ
    ok := Dt.ok
    closeL := Dt.closeL
    localL := Dt.localL
    stripL := Dt.stripL
    leafL := Dt.leafL
    carries := Dt.carries
    oc := oc'
    Tab := Dt.Tab
    Rd := Dt.Rd
    lift := Dt.lift
    tySel := Dt.tySel
    v := CoreVisit.comap Dt.Wk φ Dt.v
    l := Dt.l
    s := Dt.s
    t := Dt.t
    U := Dt.U
    hclose := Dt.hclose
    hdisj := Dt.hdisj
    hU := Dt.hU
    tq := Dt.tq
    β := Dt.β
    hL := Dt.hL
    Kmax := Dt.Kmax
    Omax := Dt.Omax
    ξ := Dt.ξ
    posR := Dt.posR
    posD := Dt.posD
    tokOfBlock := Dt.tokOfBlock
    hdir := Dt.hdir
    tin := Dt.tin
    tcl := Dt.tcl
    hcount := Dt.hcount
    turnsL := fun c off ρ a => Dt.turnsL c off ρ (φ a)
    turnsProgram := fun c off ρ a => Dt.turnsProgram c off ρ (φ a)
    lhT := Dt.lhT
    phT := Dt.phT
    outT := Dt.outT
    idIdx := Dt.idIdx
    wtIdx := Dt.wtIdx
    repB := Dt.repB
    repO := Dt.repO
    op := op'
    cls := Dt.cls
    colMap := colMap'
    dg := dg'
    HE := Dt.HE.comap φ fun a ha => (hD a).1 ha
    HP := by
      have h := ((Dt.HP.comap φ).mono_dom (D' := D' x) fun a ha => (hD a).1 ha).congr_labels
        (labR' := Kd'.labR x) (labD' := Kd'.labD x) (fun dsc a ha => hlabR dsc a ha) (fun t' a ha => hlabD t' a ha)
      rw [hKr, hKv, hKd]
      exact h
    HS := (Dt.HS.comap φ).mono_dom fun a ha => (hD a).1 ha
    Hn := Hn'
    HW := HW'
    HO :=
      { leafO := fun w' tv st hR hk col K a => by
          obtain ⟨w, hp, rfl⟩ := hreach' hR
          rw [hoc, hD]
          exact Dt.HO.leafO w tv st hp hk col K (φ a)
        compO := fun w' tv st f g hR hn hk col K a => by
          obtain ⟨w, hp, rfl⟩ := hreach' hR
          rw [hoc, CoreVisit.comap_armCR, hoc, hD]
          exact Dt.HO.compO w tv st f g hp hn hk col K (φ a)
        tensO := fun w' tv st f g hR hn col K a => by
          obtain ⟨w, hp, rfl⟩ := hreach' hR
          rw [hoc, hD, CoreVisit.comap_armTR, CoreVisit.comap_armTL]
          simp only [hoc]
          exact Dt.HO.tensO w tv st f g hp hn col K (φ a) }
    hreach := fun w' tv st f g hR hn hk col a g₂ r' hok ha he => by
      obtain ⟨w, hp, rfl⟩ := hreach' hR
      exact Dt.hreach w tv st f g hp hn hk col (φ a) g₂ r' hok ((hD a).1 ha) he
    hrefs := Dt.hrefs
    hfib := Dt.hfib
    hplace := by
      have h := Dt.hplace
      rw [hlenW] at h
      rw [hlenW', hSB, hKS, hWl, hKr]
      exact h
    hlen := by
      have h := Dt.hlen
      rw [hlenW] at h
      rw [hlenW']
      exact h
    σ := fun a => Dt.σ (φ a)
    hsv := fun col a => by
      rw [hsv, Dt.hsv, hD]
      exact Iff.rfl
    inL := fun a => Dt.inL (φ a)
    hσ := fun a ha => Dt.hσ (φ a) ((hD a).1 ha)
    tyL := Dt.tyL
    htyL := Dt.htyL
    hξin := Dt.hξin
    hposIn := by
      obtain ⟨dsc, h1, h2, h3⟩ := Dt.hposIn
      refine ⟨dsc, by rw [hKr]; exact h1, by rw [hKv]; exact h2, fun a ha => ?_⟩
      rw [hlabR dsc a ha]
      exact h3 (φ a) ((hD a).1 ha)
    hposCl := by
      obtain ⟨dsc, h1, h2, h3⟩ := Dt.hposCl
      refine ⟨dsc, by rw [hKr]; exact h1, by rw [hKv]; exact h2, fun a ha => ?_⟩
      rw [hlabR dsc a ha]
      exact h3 (φ a) ((hD a).1 ha)
    hξcl := by
      obtain ⟨k, h1, h2⟩ := Dt.hξcl
      exact ⟨k, h1, fun a ha => h2 (φ a) ((hD a).1 ha)⟩
    hO := fun col K a => by
      rw [hov, Dt.hO, hD, CoreVisit.comap_armCR, CoreVisit.ocF_comap φ hoc]
    hblk := by
      have h := Dt.hblk
      rw [hlenW] at h
      rw [hlenW', hSB, hKS]
      exact h }

/-- **The data of the block of an island core read on the tuples of `Z'` through `φ`** (Lemmas 14.36 and 14.37):
the walk, the evaluator and the visit of the core read through `φ` (`CoreWalk.comap`, `CoreEval.comap`,
`CoreVisit.comap`), on a domain `D'` whose tuples are those with their images in the domain, at segments of labels
with the programs of the readings and of the numbers of labels of the segments, the read descriptors, their values
and the descriptors of the blocks, whose labels agree on `D'` with the labels at the images; the output classes, the
diagonals and the column maps agree with those at the images, the support and the output classes of the node are
those at the images, and the native facts of the pair test are given on `D'` (`CoreNative` is not read through maps,
being a fact of the operation on the tuples). -/
def CoreLeafData.comap {W F : LabelSegment bits q r arity} {Kd : DescLabels bits q r arity eΔ eΘ}
    {D : (x : Context) → (Fin (arity x) → Fin q) → Prop} {x : Context} {pre : FoldDefs r} {nC : ℕ}
    {sv : Fin M.blocks → (Fin (arity x) → Fin q) → Prop} {ov : Fin M.blocks → Fin nC → (Fin (arity x) → Fin q) → Prop}
    {blk : FoldDefs r}
    (Dt : CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W F Kd D x pre nC sv ov blk)
    (W' F' : LabelSegment bits q' r arity') (Kd' : DescLabels bits q' r arity' eΔ eΘ)
    (D' : (x : Context) → (Fin (arity' x) → Fin q') → Prop) (sv' : Fin M.blocks → (Fin (arity' x) → Fin q') → Prop)
    (ov' : Fin M.blocks → Fin nC → (Fin (arity' x) → Fin q') → Prop)
    (φ : (Fin (arity' x) → Fin q') → Fin (arity x) → Fin q) (hD : ∀ a, D' x a ↔ D x (φ a))
    (hWl : W'.lenP.run x = W.lenP.run x) (hWr : W'.rdsProgram.run x = W.rdsProgram.run x) (hFr : F'.rdsProgram.run x = F.rdsProgram.run x)
    (hKr : Kd'.readP.run x = Kd.readP.run x) (hKv : Kd'.valsProgram.run = Kd.valsProgram.run)
    (hKd : Kd'.dirP.run x = Kd.dirP.run x)
    (hlab : ∀ ℓ a, D' x a → labelsLab W' Kd'.segment F' x ℓ a = labelsLab W Kd.segment F x ℓ (φ a))
    (hlabR : ∀ dsc a, D' x a → Kd'.labR x dsc a = Kd.labR x dsc (φ a))
    (hlabD : ∀ t a, D' x a → Kd'.labD x t a = Kd.labD x t (φ a))
    (oc' : CoreVisit.Of (Dt.Wk.comap φ) → Fin M.blocks → Fin nC → (Fin (arity' x) → Fin q') → Prop)
    (hoc : ∀ w col K a, oc' (CoreVisit.comap Dt.Wk φ w) col K a ↔ Dt.oc w col K (φ a))
    (colMap' : CoreVisit.Of (Dt.Wk.comap φ) → (Fin (arity' x) → Fin q') → Fin M.blocks → Option (Fin M.blocks))
    (hcol : ∀ w a, colMap' (CoreVisit.comap Dt.Wk φ w) a = Dt.colMap w (φ a))
    (dg' : CoreVisit.Of (Dt.Wk.comap φ) → (Fin (arity' x) → Fin q') → Prop)
    (hdg : ∀ w a, dg' (CoreVisit.comap Dt.Wk φ w) a ↔ Dt.dg w (φ a))
    (op' : Fin q' → Fin q' → Fin q' → Fin q')
    (Hn' : CoreNative (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.ok (D' x) Dt.localL Dt.stripL Dt.leafL Dt.carries op'
      Dt.cls colMap' dg' (CoreVisit.armCR (Dt.Wk.comap φ) (CoreVisit.comap Dt.Wk φ Dt.v) (.table Dt.l Dt.s Dt.t)
        Dt.U))
    (hsv : ∀ col a, sv' col a ↔ sv col (φ a)) (hov : ∀ col K a, ov' col K a ↔ ov col K (φ a)) :
    CoreLeafData (hsize := hsize) (Λ := Λ) (val := val) (n := n) (S := S) (H := H) (readers := readers) (d := d)
      (mv := mv) W' F' Kd' D' x pre nC sv' ov' blk :=
  have hDe : D' x = fun a => D x (φ a) := funext fun a => propext (hD a)
  have hrel : ∀ i, FoldRel (D' x) (fun _ _ => False) (labelsLab W' Kd'.segment F' x) pre i =
      fun a => FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre i (φ a) := fun i => by
    rw [foldRel_congr_dom (fun _ _ => False) (fun ℓ a => labelsLab W Kd.segment F x ℓ (φ a)) hlab pre i, hDe]
    exact foldRel_comap (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) φ pre i
  have hreach' : ∀ {w' tv st}, CoreReachedAt (Dt.Wk.comap φ) (Dt.Ev.comap Dt.Wk φ) Dt.leafL nC Dt.carries
      (CoreVisit.armCR (Dt.Wk.comap φ) (CoreVisit.comap Dt.Wk φ Dt.v) (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β)
      (w', tv, st) → ∃ w, CoreReachedAt Dt.Wk Dt.Ev Dt.leafL nC Dt.carries
        (CoreVisit.armCR Dt.Wk Dt.v (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β) (w, tv, st) ∧
        w' = CoreVisit.comap Dt.Wk φ w := fun {w' tv st} h => by
    obtain ⟨⟨w, tv₀, st₀⟩, hp, he⟩ := CoreReachedAt.exists_comap Dt.Wk Dt.Ev φ Dt.leafL nC Dt.carries
      (p₀ := (CoreVisit.armCR Dt.Wk Dt.v (.table Dt.l Dt.s Dt.t) Dt.U, Dt.tq, Dt.β)) h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨w, hp, rfl⟩
  Dt.comapW W' F' Kd' D' sv' ov' φ hD hWl hWr hFr hKr hKv hKd hlabR hlabD oc' hoc colMap' dg' op' Hn'
    { identLt := Dt.HW.identLt
      identO := fun w' tv st hR hk col K a => by
        obtain ⟨w, hp, rfl⟩ := hreach' hR
        rw [hoc, hrel, hD]
        exact Dt.HW.identO w tv st hp hk col K (φ a)
      stripLt := Dt.HW.stripLt
      hwt := fun w' tv st f g hR hn hk col K a hok => by
        obtain ⟨w, hp, rfl⟩ := hreach' hR
        rw [hrel, hD, hdg, hcol, CoreVisit.comap_armCR, CoreVisit.comap_stripChild]
        exact Dt.HW.hwt w tv st f g hp hn hk col K (φ a) hok
      hwt0 := fun w' tv st f g hR hn hk col K a h => by
        obtain ⟨w, hp, rfl⟩ := hreach' hR
        rw [hrel] at h
        exact Dt.HW.hwt0 w tv st f g hp hn hk col K (φ a) h
      hcov := fun w' tv st f g hR hn hk col a b ha hok hb => by
        obtain ⟨w, hp, rfl⟩ := hreach' hR
        rw [hcol] at hb
        rw [CoreVisit.comap_armCR, CoreVisit.comap_stripChild]
        exact Dt.HW.hcov w tv st f g hp hn hk col (φ a) b ((hD a).1 ha) hok hb
      hrep := fun w' tv st f g hR hn hk b K h => by
        obtain ⟨w, hp, rfl⟩ := hreach' hR
        rw [CoreVisit.comap_armCR, CoreVisit.comap_stripChild] at h ⊢
        exact Dt.HW.hrep w tv st f g hp hn hk b K h }
    hsv hov

end Leaf

end SymPlGH.Evaluation.Odd.Record
