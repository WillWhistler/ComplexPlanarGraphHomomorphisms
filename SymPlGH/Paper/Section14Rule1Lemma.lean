module

public import SymPlGH.Paper.Section14DiscRules

/-!
# Lemma 14.50 (Rule 1: a local tensor) in its printed form

The disc `Δ` is obtained by (C1) from the local tensor `Λ'` in its port and the discs `Δ₁, …, Δₘ` of an arrangement
`F` (Section 14.10). The local labels of `F` carry, at each disc, the list of its port; filled with the discs, these
are the lists `g_{Δⱼ}` at the tops of the discs (`C1Front.fillLocal`), so the map of the construction is read at the
patterns of the ports.

* `C1Front.ListsAgree`: the lists of the local labels compose at every place where two maps are composed (the legs at
  consistent lists, every tensor product at the product of the lists of its two parts);
* `C1Front.SummandsAgree`: at every tensor product of the arrangement the station has a summand to the left of the
  part on the right;
* `rule1Lam`: **the map `Λ_𝐥`** of Rule 1: the map `rule1Map` where the lists of the local labels compose, zero
  where they do not;
* `lemma_14_50`: **Lemma 14.50** with every printed clause: the value formula at every station and every labelling
  (consistent or not), the zero clause, and the finite list of the maps `Λ_𝐥`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The lists of the discs at the tops of their fillings -/

namespace C1Front

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type}

/-- **The local labels at the patterns of the ports of the discs**: every disc of the arrangement carries the list at
the top of the disc that fills it. -/
def fillLocal : ∀ {u v : List (Fin n)} (F : C1Front S u v), F.Local readers G → F.Filling readers G →
    F.Local readers G
  | _, _, .disc _ _, lab, x => (Expr.top x.1 x.2, lab.2)
  | _, _, .leg _, lab, _ => lab
  | _, _, .tensor F₁ F₂, lab, x => (lab.1, fillLocal F₁ lab.2.1 x.1, fillLocal F₂ lab.2.2 x.2)

theorem fillTops_fillLocal : ∀ {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers G)
    (x : F.Filling readers G), F.FillTops (F.fillLocal lab x) x
  | _, _, .disc _ _, _, _ => rfl
  | _, _, .leg _, _, _ => trivial
  | _, _, .tensor F₁ F₂, lab, x => ⟨fillTops_fillLocal F₁ lab.2.1 x.1, fillTops_fillLocal F₂ lab.2.2 x.2⟩

theorem labels_fillLocal : ∀ {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers G)
    (x : F.Filling readers G), F.labels (F.fillLocal lab x) x = F.labels lab x
  | _, _, .disc _ _, _, _ => rfl
  | _, _, .leg _, _, _ => rfl
  | _, _, .tensor F₁ F₂, lab, x => by
      change (lab.1, F₁.labels (F₁.fillLocal lab.2.1 x.1) x.1, F₂.labels (F₂.fillLocal lab.2.2 x.2) x.2) =
        (lab.1, F₁.labels lab.2.1 x.1, F₂.labels lab.2.2 x.2)
      rw [labels_fillLocal F₁, labels_fillLocal F₂]

theorem tsel_fillLocal : ∀ {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers G)
    (x : F.Filling readers G), F.tsel (F.fillLocal lab x) = F.tsel lab
  | _, _, .disc _ _, _, _ => rfl
  | _, _, .leg _, _, _ => rfl
  | _, _, .tensor F₁ F₂, lab, x => by
      change tsel F₁ (F₁.fillLocal lab.2.1 x.1) ++ tsel F₂ (F₂.fillLocal lab.2.2 x.2) =
        tsel F₁ lab.2.1 ++ tsel F₂ lab.2.2
      rw [tsel_fillLocal F₁, tsel_fillLocal F₂]

/-- The numbers of the letters of a front with a given word form a finite set. -/
theorem finite_tselOf (v : List (Fin n)) : Finite {tw : TSel readers // tw.letters = v} := by
  have hfin := (List.finite_length_eq (Σ a : Fin n, Fin (readers a)) v.length).to_subtype
  refine Finite.of_injective (β := {l : List (Σ a : Fin n, Fin (readers a)) | l.length = v.length})
    (fun tw => ⟨tw.1, by
      have h := congrArg List.length tw.2
      simpa [TSel.letters] using h⟩) ?_
  intro a b h
  simp only [Subtype.mk.injEq] at h
  exact Subtype.ext h

/-- **The local labels of an arrangement form a finite set.** -/
theorem finite_local [Fintype G] : ∀ {u v : List (Fin n)} (F : C1Front S u v), Finite (F.Local readers G)
  | _, v, .disc _ _ => by
      have := finite_tselOf (readers := readers) v
      exact inferInstanceAs (Finite (G × {tw : TSel readers // tw.letters = v}))
  | _, v, .leg E => by
      have := finite_tselOf (readers := readers) v
      exact inferInstanceAs (Finite (Expr.Labels G readers E × {tw : TSel readers // tw.letters = v}))
  | _, _, .tensor F₁ F₂ => by
      have := finite_local F₁
      have := finite_local F₂
      exact inferInstanceAs (Finite (G × F₁.Local readers G × F₂.Local readers G))

end C1Front

/-! ## Where the lists and the summands agree -/

section Agree

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

variable (laws) in
/-- **The lists of the local labels of an arrangement compose** at the right offset `ρ`: every leg at consistent
lists, and every tensor product at the product `top F₁ · act t (top F₂)` of the lists of its parts, the lists of the
discs being those of the local labels. -/
def C1Front.ListsAgree : H → ∀ {u v : List (Fin n)} (F : C1Front S u v), F.Local readers R.Perms → Prop
  | _, _, _, .disc _ _, _ => True
  | ρ, _, _, .leg E, lab => R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E lab.1
  | ρ, _, _, .tensor (u := u) (v := v) (v' := v') F₁ F₂, lab =>
      C1Front.ListsAgree (leftLift T.σ v' ρ) F₁ lab.2.1 ∧ C1Front.ListsAgree ρ F₂ lab.2.2 ∧
        lab.1 = F₁.topList lab.2.1 * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (F₂.topList lab.2.2)

/-- **The summands of an arrangement agree** at the right offset `ρ` and the station `c`: at every tensor product the
matching of the numbered front on the right has a summand to its left at the station. -/
def C1Front.SummandsAgree : H → Fin M.blocks → ∀ {u v : List (Fin n)} (F : C1Front S u v),
    F.Local readers R.Perms → Prop
  | _, _, _, _, .disc _ _, _ => True
  | _, _, _, _, .leg _, _ => True
  | ρ, c, _, _, .tensor (v' := v') F₁ F₂, lab =>
      match M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c with
      | some c₁ => C1Front.SummandsAgree (leftLift T.σ v' ρ) c₁ F₁ lab.2.1 ∧ C1Front.SummandsAgree ρ c F₂ lab.2.2
      | none => False

/-- **The map `Λ_𝐥` of Rule 1** (Lemma 14.50) at the right offset `ρ`, the station `c`, the local tensor `Λ'` with its
labels `μΛ`, the list `k` of the disc and the local labels `lab` of the arrangement: the map `rule1Map` where the lists
compose (`Λ'` at consistent labels, the lists of the arrangement composing, and `k` the product of the list of the
arrangement and of the list of `Λ'`), zero where they do not. -/
def rule1Lam (ρ : H) (c : Fin M.blocks) {u w v : List (Fin n)} (Λ' : Expr S u w)
    (μΛ : Expr.Labels R.Perms readers Λ') (k : R.Perms) (F : C1Front S w v) (lab : F.Local readers R.Perms) :
    MultilinearMap (RingHom.id L.K) (fun _ : Fin F.holes => M.PRow) M.PRow :=
  open Classical in
  if R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' μΛ ∧
      C1Front.ListsAgree laws T mat A readers act ρ F lab ∧
      k = F.topList lab * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ) then
    rule1Map ML T mat A readers hreaders act ρ c Λ' μΛ F lab
  else 0

/-- **The clauses of Lemma 14.50** for the local tensor `Λ'` in its port and the arrangement `F`: the value formula
at every station and every labelling, the zero clause where the lists or the summands do not agree, and the finite list
of the maps `Λ_𝐥`. -/
abbrev Rule1Clauses {u w v : List (Fin n)} (Λ' : Expr S u w) (F : C1Front S w v) : Prop :=
  (∀ (ρ : H) (c : Fin M.blocks) (μΛ : Expr.Labels R.Perms readers Λ') (k : R.Perms)
      (lab : F.Local readers R.Perms) (x : F.Filling readers R.Perms),
      stationRow ML T mat A readers hreaders ρ (Expr.comp Λ' (F.expr x)) (k, μΛ, F.labels lab x) (F.tsel lab)
          (F.tsel_letters lab) c =
        rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ k F (F.fillLocal lab x)
          (c1Vals ML T mat A readers hreaders ρ c F lab x)) ∧
  (∀ (ρ : H) (c : Fin M.blocks) (μΛ : Expr.Labels R.Perms readers Λ') (k : R.Perms)
      (lab : F.Local readers R.Perms),
      ¬ ((R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' μΛ ∧
          C1Front.ListsAgree laws T mat A readers act ρ F lab ∧
          k = F.topList lab * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ)) ∧
        C1Front.SummandsAgree T readers hreaders ρ c F lab) →
      rule1Lam ML T mat A readers hreaders act ρ c Λ' μΛ k F lab = 0) ∧
  (Set.range fun p : H × Fin M.blocks × Expr.Labels R.Perms readers Λ' × R.Perms × F.Local readers R.Perms =>
      rule1Lam ML T mat A readers hreaders act p.1 p.2.1 Λ' p.2.2.1 p.2.2.2.1 F p.2.2.2.2).Finite

variable {ML T mat A readers hreaders act}

/-- Where the summands do not agree, the map of the arrangement is zero. -/
theorem c1Map_eq_zero_of_not_summandsAgree :
    ∀ (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) {u v : List (Fin n)} (F : C1Front S u v)
      (lab : F.Local readers R.Perms),
      ¬ C1Front.SummandsAgree T readers hreaders ρ c F lab →
        c1Map ML T mat A readers hreaders act ρ h s c F lab = 0
  | _, _, _, _, _, _, .disc _ _, _, hn => absurd trivial hn
  | _, _, _, _, _, _, .leg _, _, hn => absurd trivial hn
  | ρ, h, s, c, _, _, .tensor (u := u) (u' := u') (v' := v') F₁ F₂, lab, hn => by
      rcases hc : M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c with _ | c₁
      · exact c1Map_tensor_none ρ h s c F₁ F₂ lab hc
      · have hn' : ¬ (C1Front.SummandsAgree T readers hreaders (leftLift T.σ v' ρ) c₁ F₁ lab.2.1 ∧
            C1Front.SummandsAgree T readers hreaders ρ c F₂ lab.2.2) := by
          intro h'
          apply hn
          simp only [C1Front.SummandsAgree, hc]
          exact h'
        refine MultilinearMap.ext fun X => ?_
        have hX : X = Fin.append (fun i => X (Fin.castAdd F₂.holes i)) (fun i => X (Fin.natAdd F₁.holes i)) :=
          (Fin.append_castAdd_natAdd (f := X)).symm
        rw [hX]
        change c1Map ML T mat A readers hreaders act ρ h s c (.tensor F₁ F₂) lab (Fin.append _ _) = 0
        rw [c1Map_tensor_some ρ h s c c₁ F₁ F₂ lab hc]
        rcases not_and_or.mp hn' with h₁ | h₂
        · rw [c1Map_eq_zero_of_not_summandsAgree _ _ _ c₁ F₁ lab.2.1 h₁]
          exact M.tensP_zero_left hsize _ _ _ _
        · rw [c1Map_eq_zero_of_not_summandsAgree ρ h s c F₂ lab.2.2 h₂]
          exact M.tensP_zero_right hsize _ _ _ _

/-- At consistent labels of the term of an arrangement, its lists agree. -/
theorem listsAgree_of_consistent :
    ∀ (ρ : H) {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers R.Perms)
      (x : F.Filling readers R.Perms), F.FillTops lab x →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (F.expr x) (F.labels lab x) →
      C1Front.ListsAgree laws T mat A readers act ρ F lab
  | _, _, _, .disc _ _, _, _, _, _ => trivial
  | _, _, _, .leg _, _, _, _, hc => hc
  | ρ, _, _, .tensor (u := u) (v := v) (v' := v') F₁ F₂, lab, x, ht, hc => by
      refine ⟨listsAgree_of_consistent (leftLift T.σ v' ρ) F₁ lab.2.1 x.1 ht.1 hc.1,
        listsAgree_of_consistent ρ F₂ lab.2.2 x.2 ht.2 hc.2.1, ?_⟩
      have h3 : lab.1 = Expr.top (F₁.expr x.1) (F₁.labels lab.2.1 x.1) *
          act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top (F₂.expr x.2) (F₂.labels lab.2.2 x.2)) := hc.2.2
      rw [F₁.top_labels lab.2.1 x.1 ht.1, F₂.top_labels lab.2.2 x.2 ht.2] at h3
      exact h3

variable (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
include hA hT

/-- Where the lists agree but the labels of the term of an arrangement are not consistent, a disc of the arrangement
is not consistent, and its value vanishes at every station. -/
theorem exists_c1Vals_eq_zero :
    ∀ (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (F : C1Front S u v) (lab : F.Local readers R.Perms)
      (x : F.Filling readers R.Perms), F.FillTops lab x → C1Front.ListsAgree laws T mat A readers act ρ F lab →
      ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (F.expr x) (F.labels lab x) →
      ∃ i, c1Vals ML T mat A readers hreaders ρ c F lab x i = 0
  | ρ, c, _, _, .disc _ _, lab, x, _, _, hn =>
      ⟨⟨0, Nat.zero_lt_one⟩, stationRow_eq_zero_of_not_consistent hA hT ρ x.1 x.2 lab.2.1 lab.2.2 c hn⟩
  | _, _, _, _, .leg _, _, _, _, hl, hn => absurd hl hn
  | ρ, c, _, _, .tensor (u := u) (v := v) (v' := v') F₁ F₂, lab, x, ht, hl, hn => by
      have hn' : ¬ (R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ v' ρ)
            (F₁.expr x.1) (F₁.labels lab.2.1 x.1) ∧
          R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (F₂.expr x.2)
            (F₂.labels lab.2.2 x.2)) := by
        rintro ⟨h₁, h₂⟩
        refine hn ⟨h₁, h₂, ?_⟩
        change lab.1 = Expr.top (F₁.expr x.1) (F₁.labels lab.2.1 x.1) *
          act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top (F₂.expr x.2) (F₂.labels lab.2.2 x.2))
        rw [F₁.top_labels lab.2.1 x.1 ht.1, F₂.top_labels lab.2.2 x.2 ht.2]
        exact hl.2.2
      rcases not_and_or.mp hn' with h₁ | h₂
      · obtain ⟨i, hi⟩ := exists_c1Vals_eq_zero (leftLift T.σ v' ρ)
          ((M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c).getD c) F₁ lab.2.1 x.1
          ht.1 hl.1 h₁
        refine ⟨Fin.castAdd F₂.holes i, ?_⟩
        change Fin.append _ _ (Fin.castAdd F₂.holes i) = 0
        rw [Fin.append_left]
        exact hi
      · obtain ⟨i, hi⟩ := exists_c1Vals_eq_zero ρ c F₂ lab.2.2 x.2 ht.2 hl.2.1 h₂
        refine ⟨Fin.natAdd F₁.holes i, ?_⟩
        change Fin.append _ _ (Fin.natAdd F₁.holes i) = 0
        rw [Fin.append_right]
        exact hi

omit hA hT in
/-- The values of the discs of an arrangement do not read the lists of the discs in the local labels. -/
theorem c1Vals_fillLocal : ∀ (ρ : H) (c : Fin M.blocks) {u v : List (Fin n)} (F : C1Front S u v)
    (lab : F.Local readers R.Perms) (x : F.Filling readers R.Perms),
    c1Vals ML T mat A readers hreaders ρ c F (F.fillLocal lab x) x = c1Vals ML T mat A readers hreaders ρ c F lab x
  | _, _, _, _, .disc _ _, _, _ => rfl
  | _, _, _, _, .leg _, _, _ => rfl
  | ρ, c, _, _, .tensor (v' := v') F₁ F₂, lab, x => by
      change Fin.append (c1Vals ML T mat A readers hreaders (leftLift T.σ v' ρ)
          ((M.leftOf (T.selWord readers hreaders (F₂.tsel (F₂.fillLocal lab.2.2 x.2)) (leftLift T.σ v' ρ)) c).getD c)
          F₁ (F₁.fillLocal lab.2.1 x.1) x.1)
          (c1Vals ML T mat A readers hreaders ρ c F₂ (F₂.fillLocal lab.2.2 x.2) x.2) =
        Fin.append (c1Vals ML T mat A readers hreaders (leftLift T.σ v' ρ)
          ((M.leftOf (T.selWord readers hreaders (F₂.tsel lab.2.2) (leftLift T.σ v' ρ)) c).getD c) F₁ lab.2.1 x.1)
          (c1Vals ML T mat A readers hreaders ρ c F₂ lab.2.2 x.2)
      rw [C1Front.tsel_fillLocal F₂, c1Vals_fillLocal _ _ F₁, c1Vals_fillLocal _ _ F₂]

omit hA hT in
/-- The value of a disc at a station reads the numbers of its front only through their values. -/
theorem stationRow_congr_tsel (ρ : H) {u v : List (Fin n)} (D : Expr S u v) (μ : Expr.Labels R.Perms readers D)
    {tw tw' : TSel readers} (e : tw = tw') (hw : tw.letters = v) (hw' : tw'.letters = v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ D μ tw hw c = stationRow ML T mat A readers hreaders ρ D μ tw' hw' c := by
  subst e
  rfl

omit hA hT in
/-- The letters of the selected word of a typed selection whose letters are lines at every lift are lines. -/
theorem selWord_isLine : ∀ (tw : TSel readers) (l : H), (∀ a ∈ tw.letters, ∀ l', M.isLine (T.lo l' a)) →
    ∀ y ∈ T.selWord readers hreaders tw l, M.isLine y.1
  | [], _, _, y, hy => absurd hy (by simp [LiftedLetters.selWord])
  | ⟨a, i⟩ :: rest, l, hlin, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hlin a (List.mem_cons_self ..) l
      · exact selWord_isLine rest _ (fun b hb l' => hlin b (List.mem_cons_of_mem _ hb) l') y hy

/-- **Lemma 14.50 (Rule 1: a local tensor).** Let the disc `Δ` be obtained by (C1) from the local tensor `Λ'` in its
port (an identity where there is none) and the discs `Δ₁, …, Δₘ` of the arrangement `F`, its front `v` a string of
numbered letters. Then:

1. for every right offset `ρ`, station `c`, labels `(k, μΛ, lab, x)` of `Δ` (its list `k`, the labels of `Λ'`, the
   local labels of the arrangement and its discs with their labels),
   `val_Δ(z, c) = Λ_𝐥(val_{Δ₁}(z, c_{Δ₁}), …, val_{Δₘ}(z, c_{Δₘ}))`, where `c_{Δⱼ}` is obtained from `c` by the
   matchings of the fronts and legs to the right of the front of `Δⱼ` (`c1Vals`) and `Λ_𝐥 = rule1Lam …` is the
   multilinear map at the local labels whose lists of the discs are those of their ports (`fillLocal`);
2. `Λ_𝐥` is zero where the lists or the summands do not agree at a place where two of the maps are composed;
3. the maps `Λ_𝐥` come from a finite list: as the offset, the station, the labels of `Λ'`, the list of `Δ` and the
   local labels vary, they take finitely many values. -/
theorem lemma_14_50 [Finite H] {u w v : List (Fin n)} (Λ' : Expr S u w) (F : C1Front S w v)
    (hfront : ∀ a ∈ v, ∀ l, M.isLine (T.lo l a)) :
    Rule1Clauses ML T mat A readers hreaders act Λ' F := by
  classical
  refine ⟨fun ρ c μΛ k lab x => ?_, fun ρ c μΛ k lab hn => ?_, ?_⟩
  · -- the value formula
    set lab' := F.fillLocal lab x with hlab'
    have ht : F.FillTops lab' x := F.fillTops_fillLocal lab x
    have hlabels : F.labels lab' x = F.labels lab x := F.labels_fillLocal lab x
    have htsel : F.tsel lab' = F.tsel lab := F.tsel_fillLocal lab x
    have hvals : c1Vals ML T mat A readers hreaders ρ c F lab' x = c1Vals ML T mat A readers hreaders ρ c F lab x :=
      c1Vals_fillLocal ρ c F lab x
    rw [← hvals, stationRow_congr_tsel ρ _ _ htsel.symm _ (F.tsel_letters lab') c]
    rw [show (k, μΛ, F.labels lab x) = (k, μΛ, F.labels lab' x) from by rw [hlabels]]
    by_cases hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp Λ' (F.expr x))
        (k, μΛ, F.labels lab' x)
    · have hagree : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ Λ' μΛ ∧
          C1Front.ListsAgree laws T mat A readers act ρ F lab' ∧
          k = F.topList lab' * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ) := by
        refine ⟨hc.1, listsAgree_of_consistent ρ F lab' x ht hc.2.1, ?_⟩
        have h3 := hc.2.2
        change k = Expr.top (F.expr x) (F.labels lab' x) * _ at h3
        rw [F.top_labels lab' x ht] at h3
        exact h3
      unfold rule1Lam
      split_ifs
      exact rule1 hA hT ρ c Λ' μΛ F lab' x k hc ht
        (selWord_isLine _ _ (fun a ha l => hfront a (by rw [F.tsel_letters lab'] at ha; exact ha) l))
    · rw [stationRow_eq_zero_of_not_consistent hA hT ρ _ _ _ _ c hc]
      unfold rule1Lam
      split_ifs with hagree
      · have hx : ¬ R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (F.expr x)
            (F.labels lab' x) := by
          intro hx
          refine hc ⟨hagree.1, hx, ?_⟩
          change k = Expr.top (F.expr x) (F.labels lab' x) * _
          rw [F.top_labels lab' x ht]
          exact hagree.2.2
        obtain ⟨i, hi⟩ := exists_c1Vals_eq_zero hA hT ρ c F lab' x ht hagree.2.1 hx
        exact (MultilinearMap.map_coord_zero _ i hi).symm
      · rfl
  · -- the zero clause
    unfold rule1Lam
    split_ifs with hagree
    · have hs : ¬ C1Front.SummandsAgree T readers hreaders ρ c F lab := fun hs => hn ⟨hagree, hs⟩
      unfold rule1Map
      rw [c1Map_eq_zero_of_not_summandsAgree ρ 1 1 c F lab hs]
      exact LinearMap.compMultilinearMap_zero _
    · rfl
  · -- the finite list
    have := C1Front.finite_local (readers := readers) (G := R.Perms) F
    exact Set.finite_range _

end Agree

end SymPlGH.Paper.StepsDiscs
