module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradWit

/-!
# Identities of the grading part that hold in a model

Section 43 (maps are intertwiners, and a range is given by an isometry `j` into a sum of words. The check is on
`jj^*`) and Section 44 (the scalars and their inverses), completeness direction. In a model of a shape with the
letter table of a grading part:

* two token lists pushing the same matrix give an identity that holds (`idOK_of_pushes`);
* the map test of a listed map reading a map of the model holds (`idOK_rdIds`): the projections of its letter lists
  fix it and it intertwines the actions of the reference on its first and last letters;
* the identity `Σ_i j_i j_i^† = 1` of a listed presentation whose summand slots read the weighted presenting maps
  `√w_i j_i` of a presented object holds (`idOK_sumId`);
* the identity `a a' = 1` of two scalar slots holding inverse scalars holds (`idOK_invId`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded

universe u v

/-! ### Identities from pushed matrices -/

section Push

variable {S : Shape} {A : ℕ → FM}

/-- **Two token lists pushing the same matrix give an identity that holds.** -/
theorem idOK_of_pushes {a b : List MTok} {r c : ℕ} {F G : FM}
    (ha : Pushes (S.mat A) S.rows S.cols a (r, c, F)) (hb : Pushes (S.mat A) S.rows S.cols b (r, c, G))
    (h : F = G) : S.IdOK A (a, b) := by
  subst h
  exact ⟨r, c, F, F, mres_of_pushes ha, mres_of_pushes hb, rfl⟩

/-- **The identity `a a' = 1` of two scalar slots holding inverse scalars holds.** -/
theorem idOK_invId {a a' : ℕ} {x : ℂ} (hx : x ≠ 0) (ha : S.rows a = 1 ∧ S.cols a = 1 ∧ S.mat A a = single x)
    (ha' : S.rows a' = 1 ∧ S.cols a' = 1 ∧ S.mat A a' = single x⁻¹) : S.IdOK A (invId a a') := by
  have p1 := Pushes.slot (mat := S.mat A) (rows := S.rows) (cols := S.cols) a 0
  have p2 := Pushes.slot (mat := S.mat A) (rows := S.rows) (cols := S.cols) a' 0
  rw [ha.1, ha.2.1, ha.2.2] at p1
  rw [ha'.1, ha'.2.1, ha'.2.2] at p2
  have hm := Pushes.mul p1 p2 rfl 0 0
  have hi := Pushes.idm (mat := S.mat A) (rows := S.rows) (cols := S.cols) 1 0
  refine idOK_of_pushes hm hi ?_
  funext i j
  simp only [fmul, single, fid, Finset.range_one, Finset.sum_singleton]
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hij
    simp [hx]
  · by_cases hi0 : i = 0
    · have hj0 : j ≠ 0 := fun h => hij ⟨hi0, h⟩
      simp [hi0, hj0, Ne.symm hj0]
    · simp [hi0]

end Push

/-! ### Map tests -/

section MapTest

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {g : GPart}

/-- **The map test of a listed map reading a map of the model holds**: the projections of the letter lists fix the
map and it intertwines the actions of the basis of the reference on the first and on the last letter. -/
theorem idOK_rdIds (hV : ModelTab M.r (s.mat A) s.rows s.cols (ltabOf s g) (nO s g)) (hT : TabFacts M g)
    {X Y : M.C} (hX : GoodOb M.r (nO s g) X) (hY : GoodOb M.r (nO s g) Y) {φ : X ⟶ Y} {k : ℕ} {lX lY : List ℕ}
    (hlX : M.r.ol X = lX) (hlY : M.r.ol Y = lY) (hk : Reads M.r (s.mat A) s.rows s.cols (LTab.tslot lX lY k) φ) :
    ∀ e ∈ rdIds (ltabOf s g) lX lY k, s.IdOK A e := by
  subst hlX hlY
  intro e he
  simp only [rdIds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range] at he
  rcases he with (rfl | rfl) | ⟨i, hi, rfl | rfl⟩
  · exact idOK_teq (Reads.tcomp hk (Reads.tid hV hY)) hk (Category.comp_id φ)
  · exact idOK_teq (Reads.tcomp (Reads.tid hV hX) hk) hk (Category.id_comp φ)
  · have hi' : i < s.kdim := hi
    have pX := pushes_lactT hT hX.1 hX.2 hi'
    have pY := pushes_lactT hT hY.1 hY.2 hi'
    have hm1 := Pushes.mul hk.2.2 pX rfl 0 0
    have hm2 := Pushes.mul pY hk.2.2 rfl 0 0
    refine idOK_of_pushes hm1 hm2 ?_
    have hu : i < M.r.dim M.r.u := by rw [M.u_eq, M.dim_eq 0 (Nat.zero_le _)]; exact hi'
    exact M.r.read_lact φ i hu
  · have hi' : i < s.kdim := hi
    have pX := pushes_ractT hT hX.1 hX.2 hi'
    have pY := pushes_ractT hT hY.1 hY.2 hi'
    have hm1 := Pushes.mul hk.2.2 pX rfl 0 0
    have hm2 := Pushes.mul pY hk.2.2 rfl 0 0
    refine idOK_of_pushes hm1 hm2 ?_
    have hu : i < M.r.dim M.r.u := by rw [M.u_eq, M.dim_eq 0 (Nat.zero_le _)]; exact hi'
    exact M.r.read_ract φ i hu

end MapTest

/-! ### Presentations -/

section Pres

/-- A sum of forms reading maps between the same objects reads the sum. -/
theorem Reads.sum_tr {C' : Type u} [Category.{v} C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
    {d' : MonoidalDagger C'} {r : FlatCat d'} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {k : ℕ} (hk : 0 < k)
    {X Y : C'} {t : ℕ → TM} {φ : ℕ → (X ⟶ Y)} (h : ∀ i < k, Reads r mat rows cols (t i) (φ i)) {lX lY : List ℕ}
    (hX : r.ol X = lX) (hY : r.ol Y = lY) :
    Reads r mat rows cols (lX, lY, sumTerms ((List.range k).map fun i => (t i).2.2)) (∑ i ∈ Finset.range k, φ i) := by
  refine ⟨hX.symm, hY.symm, ?_⟩
  rw [map_sum]
  exact pushes_sumTerms hk fun i hi => ⟨(h i hi).2.2, r.boxed _⟩

variable {Db : BalData} {L : Type} {Lf : L → BalObj Db.A} {T : WordCat Lf (BalObj.monoidalDagger Db.A)}

/-- The weighted inclusion of a summand times its adjoint is its weight times the inclusion times
    its adjoint. -/
theorem presWj_adj (P : PObj T) (q : P.ι) :
    presWj P q ≫ (BalObj.monoidalDagger Db.A).adjoint (presWj P q) =
      ((P.w q : ℝ) : ℂ) • (P.j q ≫ (BalObj.monoidalDagger Db.A).adjoint (P.j q)) := by
  unfold presWj
  rw [map_smulₛₗ, Complex.conj_ofReal, Linear.smul_comp, Linear.comp_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (le_of_lt (P.w_pos q))]

/-- **The weighted presenting maps of a presented object sum to the identity.** -/
theorem sum_presWj (P : PObj T) :
    ∑ q ∈ Finset.range (Fintype.card P.ι), (if h : q < Fintype.card P.ι then
      presWj P (presNum P ⟨q, h⟩) ≫ (BalObj.monoidalDagger Db.A).adjoint (presWj P (presNum P ⟨q, h⟩)) else 0) =
      𝟙 P.X := by
  rw [Finset.sum_range (fun q => if h : q < Fintype.card P.ι then
    presWj P (presNum P ⟨q, h⟩) ≫ (BalObj.monoidalDagger Db.A).adjoint (presWj P (presNum P ⟨q, h⟩)) else 0)]
  simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, presWj_adj]
  rw [Equiv.sum_comp (presNum P) (fun i => ((P.w i : ℝ) : ℂ) • (P.j i ≫ (BalObj.monoidalDagger Db.A).adjoint (P.j i)))]
  exact P.iso

/-- **The identity `Σ_i j_i j_i^† = 1` of a listed presentation holds** when its summand slots read the weighted
presenting maps of a presented object with summands. -/
theorem idOK_sumId {S : Shape} {A : ℕ → FM} {V : LTab} {N : ℕ}
    (hV : ModelTab Db.flatCat (S.mat A) S.rows S.cols V N) (P : PObj T) (hP : GoodOb Db.flatCat N P.X)
    (hne : 0 < Fintype.card P.ι) (idx : ℕ → ℕ)
    (hj : ∀ q (hq : q < Fintype.card P.ι), Reads Db.flatCat (S.mat A) S.rows S.cols
      (LTab.tslot (Db.flatCat.ol P.X) (Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, hq⟩)))) (idx q))
      (presWj P (presNum P ⟨q, hq⟩))) :
    S.IdOK A (sumId V (Db.flatCat.ol P.X) (presJs (Db.flatCat.ol P.X) (presSums P idx))) := by
  have hr := Reads.sum_tr (r := Db.flatCat) (mat := S.mat A) (rows := S.rows) (cols := S.cols) hne
    (t := fun q => tcomp (LTab.tslot (Db.flatCat.ol P.X)
      (if h : q < Fintype.card P.ι then Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, h⟩))) else []) (idx q))
      (tadj (LTab.tslot (Db.flatCat.ol P.X)
        (if h : q < Fintype.card P.ι then Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, h⟩))) else []) (idx q))))
    (φ := fun q => if h : q < Fintype.card P.ι then
      presWj P (presNum P ⟨q, h⟩) ≫ (BalObj.monoidalDagger Db.A).adjoint (presWj P (presNum P ⟨q, h⟩)) else 0)
    (fun q hq => by
      simp only [hq, ↓reduceDIte]
      exact Reads.tcomp (hj q hq) (Reads.tadj (hj q hq))) rfl rfl
  rw [sum_presWj P] at hr
  have e : (presJs (Db.flatCat.ol P.X) (presSums P idx)).map (fun j => (tcomp j (tadj j)).2.2) =
      (List.range (Fintype.card P.ι)).map fun q => (tcomp (LTab.tslot (Db.flatCat.ol P.X)
        (if h : q < Fintype.card P.ι then Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, h⟩))) else []) (idx q))
        (tadj (LTab.tslot (Db.flatCat.ol P.X)
          (if h : q < Fintype.card P.ι then Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, h⟩))) else [])
            (idx q)))).2.2 := by
    simp only [presJs, presSums, List.map_map]
    rfl
  unfold sumId
  rw [e]
  exact idOK_teq hr (Reads.tid hV hP) rfl

/-- **Every summand of a presented object is read up to a positive scalar** by a listed presenting map: the form of
its slot reads `√w_u j_u`. -/
theorem rdS_pres {S : Shape} {A : ℕ → FM} (P : PObj T) (idx : ℕ → ℕ)
    (hj : ∀ q (hq : q < Fintype.card P.ι), Reads Db.flatCat (S.mat A) S.rows S.cols
      (LTab.tslot (Db.flatCat.ol P.X) (Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, hq⟩)))) (idx q))
      (presWj P (presNum P ⟨q, hq⟩))) (u : P.ι) :
    ∃ t ∈ presJs (Db.flatCat.ol P.X) (presSums P idx), ∃ c : ℝ, 0 < c ∧
      Reads Db.flatCat (S.mat A) S.rows S.cols t ((c : ℂ) • P.j u) := by
  obtain ⟨q, rfl⟩ := (presNum P).surjective u
  refine ⟨LTab.tslot (Db.flatCat.ol P.X) (Db.flatCat.ol (real Lf (P.P (presNum P q)))) (idx q.val), ?_,
    Real.sqrt (P.w (presNum P q)), Real.sqrt_pos.2 (P.w_pos _), ?_⟩
  · simp only [presJs, presSums, List.map_map, List.mem_map, List.mem_range]
    refine ⟨q.val, q.isLt, ?_⟩
    simp only [Function.comp, q.isLt, ↓reduceDIte, Fin.eta]
  · exact hj q.val q.isLt

end Pres

end SymPlGH.Decision.Compile.Bal.OddCol
