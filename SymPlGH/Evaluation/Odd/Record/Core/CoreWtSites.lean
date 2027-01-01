module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtReadings

/-!
# The word tables of a core from the sites of its word subdivisions

Lemmas 14.36 and 14.37, with the quotient lemma of Lemma 12.4.

The keys of the segment of the word tables (`coreWtDefs`) are the sites of the word subdivisions of a context: entries
`(off, ρ, jb, m)` of the offset of a subdivision, its right lift, the port of its word and the number of its letters,
with pairwise distinct offsets, followed by one key without letters (`coreWtKeys`). A subdivision at the offset `off`
has the key at the first site of that offset, the last key at an offset of no site (`coreWtKeyOf`); the table of a
column and a class is the table at `col nC + K` (`coreWtTOf`). At a key the fibres are those of the readings of the
far and the dual letters at their places (`CoreStripPlaces`), and the word tables of the core are those of the
segment (`coreSegWordTables_of_sites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FoldDefs FoldRel)

section Keys

variable {H : Type}

/-- **The keys of the segment**: the sites, then one key without letters. -/
def coreWtKeys (sites : List (ℕ × H × (ℕ × Bool) × ℕ)) (ρ₀ : H) : List (ℕ × H × (ℕ × Bool) × ℕ) :=
  sites ++ [(0, ρ₀, (0, false), 0)]

/-- **The key of a word subdivision**: the first site of its offset, the last key at an offset of no site. -/
def coreWtKeyOf {n : ℕ} {S : CouponSignature n} (sites : List (ℕ × H × (ℕ × Bool) × ℕ)) :
    CExpr S → ℕ → H → ℕ :=
  fun _ off _ => sites.findIdx fun e => e.1 == off

/-- The table of a column and a class among the tables of a key. -/
def coreWtTOf {nb nC : ℕ} (col : Fin nb) (K : Fin nC) : ℕ := col.val * nC + K.val

/-- The table index of a column and class is in range. -/
theorem coreWtTOf_lt {nb nC : ℕ} (col : Fin nb) (K : Fin nC) : coreWtTOf col K < nb * nC := by
  unfold coreWtTOf
  calc col.val * nC + K.val < col.val * nC + nC := Nat.add_lt_add_left K.isLt _
    _ = (col.val + 1) * nC := (Nat.succ_mul _ _).symm
    _ ≤ nb * nC := Nat.mul_le_mul_right _ col.isLt

/-- The key of a site is in range. -/
theorem coreWtKeyOf_lt {n : ℕ} {S : CouponSignature n} (sites : List (ℕ × H × (ℕ × Bool) × ℕ)) (ρ₀ : H)
    (c : CExpr S) (off : ℕ) (ρ : H) : coreWtKeyOf sites c off ρ < (coreWtKeys sites ρ₀).length := by
  unfold coreWtKeyOf coreWtKeys
  rw [List.length_append, List.length_singleton]
  exact Nat.lt_succ_of_le List.findIdx_le_length

/-- **The key of a site** is the site, when the offsets of the sites are pairwise distinct. -/
theorem coreWtKeys_keyOf {n : ℕ} {S : CouponSignature n} {sites : List (ℕ × H × (ℕ × Bool) × ℕ)} (ρ₀ : H)
    (hoff : sites.Pairwise fun e e' => e.1 ≠ e'.1) {e : ℕ × H × (ℕ × Bool) × ℕ} (he : e ∈ sites) (c : CExpr S)
    (ρ : H) :
    (coreWtKeys sites ρ₀)[coreWtKeyOf sites c e.1 ρ]'(coreWtKeyOf_lt sites ρ₀ c e.1 ρ) = e := by
  have hlt : sites.findIdx (fun e' => e'.1 == e.1) < sites.length :=
    List.findIdx_lt_length_of_exists ⟨e, he, by simp⟩
  have hp := List.findIdx_getElem (w := hlt)
  simp only [beq_iff_eq] at hp
  have hs : sites[sites.findIdx (fun e' => e'.1 == e.1)] = e := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    by_contra hne
    have hne' : sites.findIdx (fun e' => e'.1 == sites[i].1) ≠ i := fun h => hne (by simp only [h])
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · exact (List.pairwise_iff_getElem.mp hoff _ _ hlt hi h) hp
    · exact (List.pairwise_iff_getElem.mp hoff _ _ hi hlt h) hp.symm
  have h₁ : (coreWtKeys sites ρ₀)[coreWtKeyOf sites c e.1 ρ]? = some e := by
    unfold coreWtKeys coreWtKeyOf
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, hs]
  rw [List.getElem?_eq_getElem (coreWtKeyOf_lt sites ρ₀ c e.1 ρ)] at h₁
  exact Option.some.inj h₁

end Keys

section Parts

variable {r : ℕ} {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ)

/-- **The segment of a concatenation of keys** is the segment of the first keys followed by that of the others, at the
start after the first. -/
theorem coreWtDefs_append : ∀ (k₁ k₂ : List κ) (s : ℕ),
    coreWtDefs (r := r) mW cnt nt mOf bF bG tab (k₁ ++ k₂) s =
      coreWtDefs (r := r) mW cnt nt mOf bF bG tab k₁ s ++
        coreWtDefs (r := r) mW cnt nt mOf bF bG tab k₂ (s + k₁.length * coreWtWidth mW nt)
  | [], _, s => by simp [coreWtDefs]
  | a :: k₁, k₂, s => by
      rw [List.cons_append, coreWtDefs, coreWtDefs, coreWtDefs_append k₁ k₂, List.append_assoc, List.length_cons,
        Nat.succ_mul, Nat.add_assoc, Nat.add_comm (k₁.length * _) (coreWtWidth mW nt)]

/-- **The part of the segment at the keys of one core is placed after the earlier keys.** -/
theorem CoreWtPlaced.of_append {pre : FoldDefs r} {k₁ k₂ k₃ : List κ} {b : ℕ}
    (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab (k₁ ++ k₂ ++ k₃) b) :
    CoreWtPlaced pre mW cnt nt mOf bF bG tab k₂ (b + k₁.length * coreWtWidth mW nt) := by
  intro j hj
  have e := coreWtDefs_append (r := r) mW cnt nt mOf bF bG tab (k₁ ++ k₂) k₃ b
  rw [coreWtDefs_append (r := r) mW cnt nt mOf bF bG tab k₁ k₂ b] at e
  have hl₁ := length_coreWtDefs (r := r) mW cnt nt mOf bF bG tab k₁ b
  have hlt : k₁.length * coreWtWidth mW nt + j <
      (coreWtDefs (r := r) mW cnt nt mOf bF bG tab (k₁ ++ k₂ ++ k₃) b).length := by
    rw [e, List.length_append, List.length_append, hl₁]
    omega
  have h := hpre _ hlt
  rw [Nat.add_assoc, h, e, List.append_assoc, List.getElem?_append_right (by omega), hl₁, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

end Parts

section Sites

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {T : LiftedLetters R n H} (VC : WordClasses T M)
  {Context : Type} {bits : BitEncoding Context} {q r : ℕ} {arity : Context → ℕ} {Δ Θ : Type}
  {eΔ : BitEncoding Δ} {eΘ : BitEncoding Θ} (W F : LabelSegment bits q r arity)
  (Kd : DescLabels bits q r arity eΔ eΘ) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop) (x : Context)
  (Wk : CoreWalk R S H d mv (Fin (arity x) → Fin q)) (Ev : CoreEval Wk M hsize Λ val) (ok : H → Fin M.blocks → Prop)
  (localL stripL leafL : ℕ → Bool) (carries : Fin S.coupons → Bool)
  {Kmax Omax : ℕ} (ξS : CoreShape Kmax Omax) (pre : FoldDefs r)
  (posS : ℕ → ℕ → Bool → ℕ) (tabOf : ℕ × Bool → H → ℕ → ℕ)

/-- **The fibres of the far readings of a key**: the fibres of the reading at the place of the far letter. -/
def coreWtBF (side : Bool) (e : ℕ × H × (ℕ × Bool) × ℕ) (k : ℕ) : ℕ :=
  (secondFibreBaseProgram W).run x + valueCount ((Kd.segment.rdsProgram.run x).take (posS e.1 k side))

/-- The label of the reading of a letter of a word subdivision at its place. -/
def coreWtLab (side : Bool) (w : CoreVisit.Of Wk) (k : ℕ) (z : Fin (arity x) → Fin q) : Fin r :=
  Kd.labR x ((Kd.readP.run x).getD (posS w.row.off k side) Kd.dR) z

/-- **The word tables of a core from the sites of its word subdivisions** (Section 12):
the segment of the word tables at the keys of the sites placed at `b` before `Lb`, every reached word subdivision a
site with its offset, lift, port and length, the readings of its letters at their places, its diagonal the agreement of
the codes of its readers, and its table at a column and a class the word table of the subdivision. -/
theorem coreSegWordTables_of_sites
    (oc : CoreVisit.Of Wk → Fin M.blocks → Fin VC.classes → (Fin (arity x) → Fin q) → Prop) (Lb : ℕ)
    (idIdx : CExpr S → ℕ → H → H → Fin M.blocks → Fin VC.classes → ℕ) (p₀ : CoreVisit.Of Wk × ℕ × ℕ)
    (identLt : ∀ c off ρ s col K, coreKind localL stripL leafL c = .ident → idIdx c off ρ s col K < Lb)
    (identO : ∀ w tv st, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) →
      coreKind localL stripL leafL w.row.node = .ident → ∀ col K z,
        oc w col K z ↔ D x z ∧
          FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre
            (idIdx w.row.node w.row.off w.row.ρ w.s col K) z)
    (colMap : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Fin M.blocks → Option (Fin M.blocks))
    (dg : CoreVisit.Of Wk → (Fin (arity x) → Fin q) → Prop)
    (sites : List (ℕ × H × (ℕ × Bool) × ℕ)) (ρ₀ : H) (hoff : sites.Pairwise fun e e' => e.1 ≠ e'.1)
    (mW : ℕ) (hm : ∀ e ∈ sites, e.2.2.2 ≤ mW) (b : ℕ)
    (hpre : CoreWtPlaced pre mW (shapeCount readers d ξS) (M.blocks * VC.classes) (fun e => e.2.2.2)
      (coreWtBF W Kd x posS false) (coreWtBF W Kd x posS true) (fun e => tabOf e.2.2.1 e.2.1) (coreWtKeys sites ρ₀) b)
    (hLb : b + (coreWtKeys sites ρ₀).length * coreWtWidth mW (M.blocks * VC.classes) ≤ Lb)
    (hfib : fibreDefs id (labelsRds W Kd.segment F x) <+: pre)
    (hb₀ : (fibreDefs id (labelsRds W Kd.segment F x)).length ≤ b) (hcount : shapeCount readers d ξS ≤ r)
    (hmem : ∀ c₀ : Fin d, (([c₀], 0, []) : CoreValue readers d) ∈ shapeValues readers d ξS)
    (v : ℕ → Fin r) (hv : ∀ j < shapeCount readers d ξS, (v j : ℕ) = j)
    (htab : ∀ e ∈ coreWtKeys sites ρ₀, ∀ t < M.blocks * VC.classes, tabOf e.2.2.1 e.2.1 t < b)
    (stripLen : CoreVisit.Of Wk → ℕ) (farIdx dualIdx : CoreVisit.Of Wk → ℕ → ℕ)
    (SP : CoreStripPlaces Wk Ev (D x) localL stripL leafL VC.classes carries (Kd.readP.run x) Kd.valsProgram.run (Kd.labR x)
      ξS posS stripLen farIdx dualIdx p₀)
    (hsite : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∃ jb, (w.row.off, w.row.ρ, jb, stripLen w) ∈ sites)
    (hdg : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ z, D x z →
        (dg w z ↔ ∀ k < stripLen w, stripCode Wk w (farIdx w k) z = stripCode Wk w (dualIdx w k) z))
    (hrel : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ jb, (w.row.off, w.row.ρ, jb, stripLen w) ∈ sites →
        ∀ col K z, FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre
          (tabOf jb w.row.ρ (coreWtTOf col K)) z ↔ ok w.row.ρ col ∧ D x z ∧
            (colMap w z col).bind (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ) = some K)
    (hcov : ∀ w tv st f g, CoreReachedAt Wk Ev leafL VC.classes carries p₀ (w, tv, st) → w.row.node = .comp f g →
      coreKind localL stripL leafL (.comp f g) = .strip → ∀ col z b', D x z → ok w.row.ρ col →
        colMap w z col = some b' →
          (VC.classOf (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f g)).row.ρ b').isSome) :
    CoreSegWordTables Wk Ev ok (D x) localL stripL leafL VC.classes carries oc
      (FoldRel (D x) (fun _ _ => False) (labelsLab W Kd.segment F x) pre) Lb idIdx
      (coreWtIdx VC b mW (M.blocks * VC.classes) (coreWtKeyOf sites) coreWtTOf) (fun K => (VC.rep K).2) VC.classOf
      colMap dg p₀ := by
  refine coreSegWordTables_of_segment VC Wk Ev ok (D x) localL stripL leafL carries
    (labelsLab W Kd.segment F x) pre mW (shapeCount readers d ξS) (M.blocks * VC.classes) (fun e => e.2.2.2)
    (coreWtBF W Kd x posS false) (coreWtBF W Kd x posS true) (fun e => tabOf e.2.2.1 e.2.1) (coreWtKeys sites ρ₀) b
    coreWtTOf colMap dg oc Lb idIdx p₀ identLt identO hpre (coreWtKeyOf sites) coreWtTOf_lt
    (fun c off ρ _ => coreWtKeyOf_lt sites ρ₀ c off ρ) hLb (coreWtLab Kd x Wk posS false)
    (coreWtLab Kd x Wk posS true) v (fun w tv st f g hw hc hk => ?_) hcov
  obtain ⟨jb, hjb⟩ := hsite w tv st f g hw hc hk
  have hkey := coreWtKeys_keyOf ρ₀ hoff hjb (.comp f g) w.row.ρ
  simp only at hkey
  have hmemK : (w.row.off, w.row.ρ, jb, stripLen w) ∈ coreWtKeys sites ρ₀ := List.mem_append_left _ hjb
  have hdesc := SP.hpos w tv st f g hw hc hk
  have hfacts := coreWtKeyFacts_of_readings VC W F Kd D x Wk ok ξS pre mW (M.blocks * VC.classes) (fun e => e.2.2.2)
    (coreWtBF W Kd x posS false) (coreWtBF W Kd x posS true) (fun e => tabOf e.2.2.1 e.2.1) (coreWtKeys sites ρ₀) b
    coreWtTOf colMap dg hfib hb₀ hcount hmem v hv w f g (coreWtKeyOf sites (.comp f g) w.row.off w.row.ρ)
    (coreWtKeyOf_lt sites ρ₀ _ _ _) (fun k => posS w.row.off k false) (fun k => posS w.row.off k true)
    (fun k => (Kd.readP.run x).getD (posS w.row.off k false) Kd.dR)
    (fun k => (Kd.readP.run x).getD (posS w.row.off k true) Kd.dR)
    (fun k z => stripCode Wk w (farIdx w k) z) (fun k z => stripCode Wk w (dualIdx w k) z)
  rw [hkey] at hfacts
  refine hfacts (fun k hk' => ?_) (fun k _ => rfl) (fun k _ => rfl) (hm _ hjb) (htab _ hmemK) (hdg w tv st f g hw hc hk)
    (hrel w tv st f g hw hc hk jb hjb)
  obtain ⟨dF, dG, h₁, h₂, h₃, h₄, h₅⟩ := hdesc k hk'
  have e₁ : (Kd.readP.run x).getD (posS w.row.off k false) Kd.dR = dF := by
    rw [List.getD_eq_getElem?_getD, h₁, Option.getD_some]
  have e₂ : (Kd.readP.run x).getD (posS w.row.off k true) Kd.dR = dG := by
    rw [List.getD_eq_getElem?_getD, h₂, Option.getD_some]
  rw [e₁, e₂]
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end Sites

end SymPlGH.Evaluation.Odd.Record
