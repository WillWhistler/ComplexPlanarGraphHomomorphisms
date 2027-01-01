module

public import SymPlGH.Decision.Compile.Bal.Univ.SymComplete
public import SymPlGH.Decision.Compile.Bal.Listed
public import SymPlGH.Decision.Compile.Bal.Queries
public import SymPlGH.Decision.Compile.Bal.SkelSupply

@[expose] public section

attribute [local simp] Function.swap

/-!
# Models of a shape along a change of its matrix list

Section 43 with Theorem 45.2. The listed data, the actions of the reference and the checks
of the symmetry of a shape read only the slots of the swaps, the passages, the maps `b`, the blocks of the
decompositions, the symmetric generators, the generators of the whole category and the actions
(`Shape.UsedOK`). A shape `s.withME m e` with another matrix list `m` and other further identities `e`, whose
matrices `A'` agree with `A` at those slots (sizes and values, `Shape.AgreeAt`), has the same models and data:
a model of `s` at `A` is a model of `s.withME m e` at `A'` (`Model.withME`) with the same data
(`Model.WData.withME`), the data are read from the shape and pass the listed checks there exactly when they do
for `s` (`Model.WData.Matches.withME`, `Model.ListedChecksAt.withME`), the listed terms of every tested space
are the same (`Model.hterms_withME`), and the checks of the symmetry transfer (`Shape.SymChecks.withME`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run

namespace Shape

/-- **The shape `s` with the matrix list `m` and the further identities `e`.** -/
def withME (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok)) :
    Shape :=
  (s.1, s.2.1, m, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.1, e, s.2.2.2.2.2.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2.2.2)

variable (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC)))) (e : List (List MTok × List MTok))

/-- The matrices of `s.withME m e` are `m`. -/
@[simp] theorem mats_withME : (s.withME m e).mats = m := rfl
/-- Replacing matrices and identities gives the new identities. -/
@[simp] theorem extra_withME : (s.withME m e).extra = e := rfl
/-- Replacing matrices and identities keeps the queries. -/
@[simp] theorem queries_withME : (s.withME m e).queries = s.queries := rfl

/-- Completing a shape commutes with replacing its matrices and identities. -/
theorem fillUniv_withME : (s.withME m e).fillUniv = s.fillUniv.withME m e := rfl

/-- Replacing matrices and identities keeps the letter codes. -/
theorem gc_withME (L : (s.withME m e).Sym ⊕ (s.withME m e).Rem) : (s.withME m e).gc L = s.gc L := by
  cases L <;> rfl

/-- Replacing the matrices and identities keeps the letter lists of general words. -/
theorem gl'_withME : ∀ X : Word ((s.withME m e).Sym ⊕ (s.withME m e).Rem), (s.withME m e).gl' X = s.gl' X
  | .empty => rfl
  | .letter L => congrArg (fun c => [c]) (gc_withME s m e L)
  | .tensor X Y => by
    show (s.withME m e).gl' X ++ (s.withME m e).gl' Y = s.gl' X ++ s.gl' Y
    rw [gl'_withME X, gl'_withME Y]

/-- Replacing the matrices and identities keeps the letter lists of remainders. -/
theorem rl_withME (i : Option (s.withME m e).Rem) : (s.withME m e).rl i = s.rl i := by
  cases i <;> rfl

/-- Replacing the matrices and identities keeps the letter lists of symmetric words. -/
theorem sl_withME (U : Word (s.withME m e).Sym) : (s.withME m e).sl U = s.sl U := rfl

/-- Replacing queries keeps the letter codes. -/
theorem gc_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ)))
    (L : (s.withQueries qs).Sym ⊕ (s.withQueries qs).Rem) : (s.withQueries qs).gc L = s.gc L := by
  cases L <;> rfl

/-- Replacing queries keeps the code lists of words. -/
theorem gl'_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) :
    ∀ X : Word ((s.withQueries qs).Sym ⊕ (s.withQueries qs).Rem), (s.withQueries qs).gl' X = s.gl' X
  | .empty => rfl
  | .letter L => congrArg (fun c => [c]) (gc_withQueries s qs L)
  | .tensor X Y => by
    show (s.withQueries qs).gl' X ++ (s.withQueries qs).gl' Y = s.gl' X ++ s.gl' Y
    rw [gl'_withQueries qs X, gl'_withQueries qs Y]

/-- Changing the queries keeps the letter lists of remainders. -/
theorem rl_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (i : Option (s.withQueries qs).Rem) :
    (s.withQueries qs).rl i = s.rl i := by
  cases i <;> rfl

/-- Changing the queries keeps the letter lists of symmetric words. -/
theorem sl_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (U : Word (s.withQueries qs).Sym) :
    (s.withQueries qs).sl U = s.sl U := rfl

/-- Replacing the matrices and identities keeps the sizes of code lists. -/
theorem csz_withME (l : List ℕ) : (s.withME m e).csz l = s.csz l := rfl
/-- Changing the queries keeps the matrices. -/
theorem mat_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (A : ℕ → FM) (k : ℕ) :
    (s.withQueries qs).mat A k = s.mat A k := rfl
/-- Changing the queries keeps the row counts. -/
theorem rows_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (k : ℕ) :
    (s.withQueries qs).rows k = s.rows k := rfl
/-- Changing the queries keeps the column counts. -/
theorem cols_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (k : ℕ) :
    (s.withQueries qs).cols k = s.cols k := rfl

/-- Changing the queries keeps the action slot sizes. -/
theorem actSz_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) {c : ℕ} (h : RowsEnc.ActSz s c) :
    RowsEnc.ActSz (s.withQueries qs) c := h

/-- Replacing the matrices and identities keeps the encoding block entries. -/
theorem eall_withME : (s.withME m e).eall = s.eall := rfl
/-- Replacing the matrices and identities keeps the listed maps `b`. -/
theorem bmaps_withME : (s.withME m e).bmaps = s.bmaps := rfl
/-- Replacing the matrices and identities keeps the canonical symmetric words. -/
theorem canonS_withME (l : List ℕ) : (s.withME m e).canonS l = s.canonS l := rfl
/-- Changing the queries keeps the encoding block entries. -/
theorem eall_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) : (s.withQueries qs).eall = s.eall := rfl
/-- Changing the queries keeps the listed maps `b`. -/
theorem bmaps_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) : (s.withQueries qs).bmaps = s.bmaps := rfl

/-- Replacing the matrices and identities keeps the left action slots. -/
theorem actLIdx_withME (c i : ℕ) : (s.withME m e).actLIdx c i = s.actLIdx c i := rfl
/-- Replacing the matrices and identities keeps the right action slots. -/
theorem actRIdx_withME (c i : ℕ) : (s.withME m e).actRIdx c i = s.actRIdx c i := rfl
/-- Changing the queries keeps the left action slots. -/
theorem actLIdx_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (c i : ℕ) :
    (s.withQueries qs).actLIdx c i = s.actLIdx c i := rfl
/-- Changing the queries keeps the right action slots. -/
theorem actRIdx_withQueries (qs : List (List ℕ × List ℕ × List (List ℕ))) (c i : ℕ) :
    (s.withQueries qs).actRIdx c i = s.actRIdx c i := rfl

/-- The slot `k` of `m` has the sizes of the slot `k` of `s`, and `A'` agrees with `A` there. -/
def AgreeAt (A A' : ℕ → FM) (k : ℕ) : Prop :=
  (m.getD k (0, 0, none)).1 = s.rows k ∧ (m.getD k (0, 0, none)).2.1 = s.cols k ∧ A' k = A k

/-- **The slots read by the data, the actions and the symmetry** satisfy `P`. -/
structure UsedOK (P : ℕ → Prop) : Prop where
  swap : ∀ a b, a < s.nsym → b < s.nsym → P (s.swapIdx a b)
  pass : ∀ a l, a < s.nsym → l < s.nrem → P (s.passIdx a l)
  bmap : ∀ b ∈ s.bmaps, P b.2.2.2
  eall : ∀ x ∈ s.eall, P x.2.2
  sym : ∀ g ∈ s.symGens, P g.2.2
  cat : ∀ c ∈ s.catGens, P c.2.2
  actL : ∀ c ≤ s.dims.length, ∀ i < s.kdim, P (s.actLIdx c i)
  actR : ∀ c ≤ s.dims.length, ∀ i < s.kdim, P (s.actRIdx c i)

variable {s m e}

/-- Where the new matrices agree with the old, the matrix of slot `k` is unchanged. -/
theorem mat_withME {A A' : ℕ → FM} {k : ℕ} (h : s.AgreeAt m A A' k) :
    (s.withME m e).mat A' k = s.mat A k := by
  simp only [mat, rows, cols, mats_withME]
  rw [h.1, h.2.1, h.2.2]; rfl

/-- Where the new matrices agree with the old, the row count of slot `k` is unchanged. -/
theorem rows_withME {A A' : ℕ → FM} {k : ℕ} (h : s.AgreeAt m A A' k) : (s.withME m e).rows k = s.rows k :=
  h.1

/-- Where the new matrices agree with the old, the column count of slot `k` is unchanged. -/
theorem cols_withME {A A' : ℕ → FM} {k : ℕ} (h : s.AgreeAt m A A' k) : (s.withME m e).cols k = s.cols k :=
  h.2.1

/-- Under `UsedOK P`, the slot of every symmetric generator satisfies `P`. -/
theorem UsedOK.allSym {P : ℕ → Prop} (h : s.UsedOK P) : ∀ g ∈ s.allSym, P g.2.2 := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h.sym g hg
  · simp only [swapGens, List.mem_flatMap, List.mem_map, List.mem_range] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    exact h.swap a b ha hb

/-- Under `UsedOK P`, the slot of every encoding block entry satisfies `P`. -/
theorem UsedOK.eblk {P : ℕ → Prop} (h : s.UsedOK P) {i l : ℕ} : ∀ x ∈ s.eblk i l, P x.2.2 :=
  fun x hx => h.eall x (s.mem_eall hx)

/-- The size of a letter code is zero beyond the letters. -/
theorem cdim_of_lt {c : ℕ} (hc : s.dims.length < c) : s.cdim c = 0 := by
  have h0 : c ≠ 0 := by omega
  simp only [cdim, h0, ite_false, dim]
  rw [List.getD_eq_default _ _ (by omega)]

/-- **The action matrices read by a model** agree along an agreement at the used slots. -/
theorem fbox_act_withME {A A' : ℕ → FM} (hu : s.UsedOK (s.AgreeAt m A A')) (c i : ℕ) (hi : i < s.kdim) :
    fbox ((s.withME m e).cdim c) ((s.withME m e).cdim c) ((s.withME m e).mat A' ((s.withME m e).actLIdx c i)) =
      fbox (s.cdim c) (s.cdim c) (s.mat A (s.actLIdx c i)) ∧
    fbox ((s.withME m e).cdim c) ((s.withME m e).cdim c) ((s.withME m e).mat A' ((s.withME m e).actRIdx c i)) =
      fbox (s.cdim c) (s.cdim c) (s.mat A (s.actRIdx c i)) := by
  by_cases hc : c ≤ s.dims.length
  · exact ⟨congrArg _ (mat_withME (hu.actL c hc i hi)), congrArg _ (mat_withME (hu.actR c hc i hi))⟩
  · have h0 : s.cdim c = 0 := cdim_of_lt (by omega)
    have h0' : (s.withME m e).cdim c = 0 := h0
    rw [h0, h0']
    exact ⟨funext fun _ => funext fun _ => by simp [fbox], funext fun _ => funext fun _ => by simp [fbox]⟩

end Shape

namespace Model

variable {s : Shape} {A A' : ℕ → FM} {m : List (ℕ × ℕ × Option (List (List NumC)))}

/-- Replacing matrices and identities keeps the codes of remainder positions. -/
theorem ocode_withME (s : Shape) (m : List (ℕ × ℕ × Option (List (List NumC))))
    (e : List (List MTok × List MTok)) (i : Option s.Rem) : (s.withME m e).ocode i = s.ocode i := by
  cases i <;> rfl

/-- **A model of `s` at `A` is a model of `s.withME m e` at `A'`** when the matrices agree at the used slots. -/
def withME (M : Model s A) (e : List (List MTok × List MTok)) (hu : s.UsedOK (s.AgreeAt m A A')) :
    Model (s.withME m e) A' where
  C := M.C
  cat := M.cat
  mon := M.mon
  preadd := M.preadd
  lin := M.lin
  mpre := M.mpre
  mlin := M.mlin
  d := M.d
  r := M.r
  Lt := M.Lt
  ol_Lt := M.ol_Lt
  u_eq := M.u_eq
  dim_eq := M.dim_eq
  lact_one c hc i hi := (M.lact_one c hc i hi).trans (Shape.fbox_act_withME hu c i hi).1.symm
  ract_one c hc i hi := (M.ract_one c hc i hi).trans (Shape.fbox_act_withME hu c i hi).2.symm
  lact_cons := M.lact_cons
  ract_cons := M.ract_cons
  fProgram_single := M.fProgram_single
  fProgram_cons := M.fProgram_cons

variable {M : Model s A} (e : List (List MTok × List MTok)) (hu : s.UsedOK (s.AgreeAt m A A'))

/-- The data at the changed matrices. -/
def WData.withME (Dt : M.WData) : (M.withME e hu).WData :=
  ⟨Dt.P, Dt.bs, Dt.E, Dt.gens, Dt.G⟩

/-- The model along a change of matrices has the same listed maps at each pair of words. -/
theorem atUV_withME {U V : Word s.Sym} (o : Option (Σ U V : Word s.Sym, real M.D U ⟶ real M.D V)) :
    (M.withME e hu).atUV U V o = M.atUV U V o := by
  rcases o with _ | ⟨U', V', φ⟩
  · rfl
  · simp only [Model.atUV]
    rfl

/-- Matching data still match after replacing the matrices and identities. -/
theorem WData.Matches.withME {Dt : M.WData} (hD : Dt.Matches) : (Dt.withME e hu).Matches where
  swap a b := (hD.swap a b).trans (Shape.mat_withME (hu.swap a.val b.val a.isLt b.isLt)).symm
  remPass a l := (hD.remPass a l).trans (Shape.mat_withME (hu.pass a.val l.val a.isLt l.isLt)).symm
  bs_to {i j} x := by
    obtain ⟨b, hb, h1, h2, h3, h4⟩ := hD.bs_to (i := i) (j := j) x
    exact ⟨b, hb, h1.trans (ocode_withME s m e i).symm, h2.trans (ocode_withME s m e j).symm, h3,
      h4.trans (Shape.mat_withME (hu.bmap b hb)).symm⟩
  bs_from b hb i j h1 h2 := by
    obtain ⟨x, hx, hr⟩ := hD.bs_from b hb i j (h1.trans (ocode_withME s m e i))
      (h2.trans (ocode_withME s m e j))
    exact ⟨x, hx, hr.trans (Shape.mat_withME (hu.bmap b hb)).symm⟩
  blocks i l := by
    rw [ocode_withME s m e i]
    refine (forall₂_and_mem (hD.blocks i l) (P := fun x => x ∈ s.eblk (s.ocode i) l.val)
      fun x hx => hx).imp ?_
    intro y x hxy
    exact ⟨hxy.1.1, hxy.1.2.1, hxy.1.2.2.trans (Shape.mat_withME (hu.eblk x hxy.2)).symm⟩
  gens U V f := by
    refine (hD.gens U V f).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg, hU, hV, hr⟩
      exact ⟨g, hg, hU, hV, hr.trans (Shape.mat_withME (hu.allSym g hg)).symm⟩
    · rintro ⟨g, hg, hU, hV, hr⟩
      exact ⟨g, hg, hU, hV, hr.trans (Shape.mat_withME (hu.allSym g hg))⟩
  G X Y f := by
    refine (hD.G X Y f).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg, hX, hY, hr⟩
      exact ⟨g, hg, hX, hY, hr.trans (Shape.mat_withME (hu.cat g hg)).symm⟩
    · rintro ⟨g, hg, hX, hY, hr⟩
      exact ⟨g, hg, hX, hY, hr.trans (Shape.mat_withME (hu.cat g hg))⟩

/-- A slot check that holds and whose matrix agrees still holds after the change of matrices. -/
theorem slotOK_withME {k : ℕ} (hk : s.AgreeAt m A A' k) {X Y : M.C} (h : M.SlotOK X Y k) :
    (M.withME e hu).SlotOK X Y k := by
  obtain ⟨hr, hc, f, hf⟩ := h
  exact ⟨(Shape.rows_withME hk).trans hr, (Shape.cols_withME hk).trans hc, f,
    hf.trans (Shape.mat_withME hk).symm⟩

/-- A model with correctly read slots still has them after replacing the matrices and identities. -/
theorem SlotsRead.withME (hS : M.SlotsRead) : (M.withME e hu).SlotsRead where
  swap a b := slotOK_withME e hu (hu.swap a.val b.val a.isLt b.isLt) (hS.swap a b)
  remPass a l := slotOK_withME e hu (hu.pass a.val l.val a.isLt l.isLt) (hS.remPass a l)
  bmap b hb i j h1 h2 := slotOK_withME e hu (hu.bmap b hb)
    (hS.bmap b hb i j (h1.trans (ocode_withME s m e i)) (h2.trans (ocode_withME s m e j)))
  block i l x hx := by
    rw [ocode_withME s m e i] at hx
    exact slotOK_withME e hu (hu.eblk x hx) (hS.block i l x hx)
  symGen g hg := slotOK_withME e hu (hu.allSym g hg) (hS.symGen g hg)
  catGen g hg := slotOK_withME e hu (hu.cat g hg) (hS.catGen g hg)

/-- The change of matrices keeps the readings of maps. -/
theorem read_withME {X Y : (M.withME e hu).C} (f : X ⟶ Y) : (M.withME e hu).r.read f = M.r.read f := rfl

/-- Changing the queries of a model does not change the reading of maps. -/
theorem read_withQ (qs : List (List ℕ × List ℕ × List (List ℕ))) {X Y : (M.withQ qs).C} (f : X ⟶ Y) :
    (M.withQ qs).r.read f = M.r.read f := rfl

/-- The change of matrices keeps the base maps of the symmetric generators. -/
theorem base_withME {g : List ℕ × List ℕ × ℕ} (hg : g ∈ s.allSym) :
    (M.withME e hu).base g = M.base g := by
  show M.ofR ((s.withME m e).mat A' g.2.2) = M.ofR (s.mat A g.2.2)
  rw [Shape.mat_withME (hu.allSym g hg)]

/-- The change of matrices keeps the values of terms. -/
theorem tv_withME : ∀ t : UTm, (M.withME e hu).tv t = M.tv t
  | .id _ => rfl
  | .comp f g => by
    rw [Model.tv, Model.tv, tv_withME f, tv_withME g]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rcases M.tv g with _ | ⟨U', V', ψ⟩ <;> rfl
  | .tensor f g => by
    rw [Model.tv, Model.tv, tv_withME f, tv_withME g]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rcases M.tv g with _ | ⟨U', V', ψ⟩ <;> rfl
  | .adj f => by
    rw [Model.tv, Model.tv, tv_withME f]
    rcases M.tv f with _ | ⟨U, V, φ⟩ <;> rfl
  | .assoc _ _ _ => rfl
  | .assocI _ _ _ => rfl
  | .lu _ => rfl
  | .luI _ => rfl
  | .ru _ => rfl
  | .ruI _ => rfl
  | .gen k => by
    unfold Model.tv
    split <;> split
    · rename_i _ hk
      exact congrArg (fun f : real M.D (s.canonS (s.gen k).1) ⟶ real M.D (s.canonS (s.gen k).2.1) =>
        (some ⟨s.canonS (s.gen k).1, s.canonS (s.gen k).2.1, f⟩ :
          Option (Σ U V : Word s.Sym, real M.D U ⟶ real M.D V))) (base_withME e hu (s.gen_mem hk))
    · rename_i h1 h2; exact absurd h1 h2
    · rename_i h1 h2; exact absurd h2 h1
    · rfl

/-- The change of matrices keeps the values of optional terms. -/
theorem bind_tv_withME (o : Option UTm) : o.bind (M.withME e hu).tv = o.bind M.tv := by
  rcases o with _ | u
  · rfl
  · exact tv_withME e hu u

/-- The change of matrices keeps the listed diagrams. -/
theorem lvals_withME (U V : Word s.Sym) : (M.withME e hu).lvals U V = M.lvals U V := by
  show s.queries.flatMap (fun q => if s.canonS q.1 = U ∧ s.canonS q.2.1 = V then
      q.2.2.filterMap (fun t => (M.withME e hu).atUV U V ((decT t).bind (M.withME e hu).tv))
      else []) = s.queries.flatMap (fun q => if s.canonS q.1 = U ∧ s.canonS q.2.1 = V then
      q.2.2.filterMap (fun t => M.atUV U V ((decT t).bind M.tv)) else [])
  refine List.flatMap_congr fun q _ => ?_
  split_ifs
  · refine List.filterMap_congr rfl fun t _ => ?_
    rw [bind_tv_withME e hu]
    exact atUV_withME e hu _
  · rfl

/-- The change of matrices keeps the block terms. -/
theorem bterms_withME (i j : Option s.Rem) (U V : Word s.Sym) :
    (M.withME e hu).bterms i j U V = M.bterms i j U V := by
  show s.bmaps.flatMap (fun b => if b.1 = (s.withME m e).ocode i ∧ b.2.1 = (s.withME m e).ocode j then
      ((M.withME e hu).lvals U (.tensor (s.canonS b.2.2.1) V)).map fun σ =>
        term (M.ofR ((s.withME m e).mat A' b.2.2.2) : rem M.R i ⊗ real M.D (s.canonS b.2.2.1) ⟶ rem M.R j) σ
      else []) = M.bterms i j U V
  refine List.flatMap_congr fun b hb => ?_
  have e1 := ocode_withME s m e i
  have e2 := ocode_withME s m e j
  have hm : (s.withME m e).mat A' b.2.2.2 = s.mat A b.2.2.2 := Shape.mat_withME (hu.bmap b hb)
  split_ifs with h1 h2 h2
  · rw [hm]
    exact congrArg _ (lvals_withME e hu U _)
  · rw [e1, e2] at h1; exact absurd h1 h2
  · rw [e1, e2] at h1; exact absurd h2 h1
  · rfl

/-- The change of matrices keeps the range terms. -/
theorem rterms_withME (i j : Option s.Rem) (U V : Word s.Sym) :
    (M.withME e hu).rterms i j U V = M.rterms i j U V := by
  unfold Model.rterms
  split <;> split
  · exact congrArg _ (lvals_withME e hu U _)
  · rename_i h1 h2; exact absurd h1 h2
  · rename_i h1 h2; exact absurd h2 h1
  · rfl

/-- **The listed terms of every tested space are unchanged.** -/
theorem hterms_withME (i j : Option s.Rem) (U V : Word s.Sym) :
    (M.withME e hu).hterms i j U V = M.hterms i j U V := by
  show (M.withME e hu).bterms i j U V ++ (M.withME e hu).rterms i j U V = M.bterms i j U V ++ M.rterms i j U V
  rw [bterms_withME e hu, rterms_withME e hu]
  rfl

/-- The change of matrices keeps the listed memberships. -/
theorem lmem_withME {i : Option s.Rem} {U : Word s.Sym} {j : Option s.Rem} {V : Word s.Sym}
    {f : normal M.R M.D i U ⟶ normal M.R M.D j V} : (M.withME e hu).LMem i U j V f ↔ M.LMem i U j V f := by
  show f ∈ Submodule.span ℂ {f | f ∈ (M.withME e hu).hterms i j U V} ↔ _
  rw [hterms_withME e hu]
  rfl

/-- The listed checks still hold after replacing the matrices and identities. -/
theorem ListedChecksAt.withME {Dt : M.WData} (hck : M.ListedChecksAt Dt) :
    (M.withME e hu).ListedChecksAt (Dt.withME e hu) where
  slots := hck.slots.withME e hu
  unitary := hck.unitary
  isometric := hck.isometric
  pairs x y := (lmem_withME e hu).2 (hck.pairs x y)
  adjoints x := (lmem_withME e hu).2 (hck.adjoints x)
  remainder b l x hx y hy := (lmem_withME e hu).2 (hck.remainder b l x hx y hy)
  range i m x hx y hy := (lmem_withME e hu).2 (hck.range i m x hx y hy)
  pfx i := fun b x hx y hy => (lmem_withME e hu).2 (hck.pfx i b x hx y hy)
  slides := hck.slides
  passages l U V g hg := (lmem_withME e hu).2 (hck.passages l U V g hg)
  catSlides := hck.catSlides
  contexts X Y g hg i hi q₀ hq₀ q₀' hq₀' := (lmem_withME e hu).2 (hck.contexts X Y g hg i hi q₀ hq₀ q₀' hq₀')

/-- **A property of the readings of the listed terms of every tested space transfers** to the model at the
changed matrices. -/
theorem hterms_withME_of {P : List ℕ → List ℕ → FM → Prop}
    (h : ∀ (i j : Option s.Rem) (U V : Word s.Sym), ∀ f ∈ M.hterms i j U V,
      P (s.rl i ++ s.sl U) (s.rl j ++ s.sl V) (M.r.read f)) :
    ∀ (i j : Option (s.withME m e).Rem) (U V : Word (s.withME m e).Sym), ∀ f ∈ (M.withME e hu).hterms i j U V,
      P ((s.withME m e).rl i ++ (s.withME m e).sl U) ((s.withME m e).rl j ++ (s.withME m e).sl V)
        ((M.withME e hu).r.read f) := by
  intro i j U V f hf
  have e1 := hterms_withME (M := M) e hu i j U V
  rw [e1] at hf
  rw [read_withME, Shape.rl_withME, Shape.rl_withME, Shape.sl_withME, Shape.sl_withME]
  exact h i j U V f hf

end Model

namespace Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- **A property of the readings of the blocks of the encodings transfers** to the model with other queries. -/
theorem encodings_withQ_of {Dt : M.WData} {P : List ℕ → List ℕ → FM → Prop}
    (h : ∀ X : Word (s.Sym ⊕ s.Rem), ∀ p ∈ encodings Dt.P Dt.E X,
      P (s.gl' X) (s.rl p.1 ++ s.sl p.2.1) (M.r.read p.2.2)) :
    ∀ X : Word ((s.withQueries qs).Sym ⊕ (s.withQueries qs).Rem), ∀ p ∈ encodings (Dt.withQ qs).P (Dt.withQ qs).E X,
      P ((s.withQueries qs).gl' X) ((s.withQueries qs).rl p.1 ++ (s.withQueries qs).sl p.2.1)
        ((M.withQ qs).r.read p.2.2) := by
  intro X p hp
  rw [read_withQ, Shape.gl'_withQueries, Shape.rl_withQueries, Shape.sl_withQueries]
  exact h X p hp

/-- The listed checks after changing the queries twice hold after the second change alone. -/
theorem ListedChecksAt.withQ_withQ {Dt : M.WData} (qs' : List (List ℕ × List ℕ × List (List ℕ)))
    (h : ((M.withQ qs).withQ qs').ListedChecksAt ((Dt.withQ qs).withQ qs')) :
    (M.withQ qs').ListedChecksAt (Dt.withQ qs') := h

end Model

namespace Shape

variable {s : Shape} {A A' : ℕ → FM} {m : List (ℕ × ℕ × Option (List (List NumC)))}
  {e : List (List MTok × List MTok)}

/-- Replacing the matrices and identities keeps the symmetric shape conditions. -/
theorem SymShapeOK.withME (h : s.SymShapeOK) : (s.withME m e).SymShapeOK :=
  ⟨h.nsym, h.two, h.dim, h.cup0, h.cup1⟩

/-- **The checks of the symmetry transfer** to a shape whose matrices agree at the used slots, given a model
of `s` whose map tests pass. -/
theorem SymChecks.withME (hsym : s.SymChecks A) (hok : s.SymShapeOK) (M : Model s A) (hS : M.SlotsRead)
    (hu : s.UsedOK (s.AgreeAt m A A')) : (s.withME m e).SymChecks A' := by
  have h := Model.symPairs_eq (M := M) hS hsym hok
  refine Shape.symChecks_of_model (M.withME e hu) (hS.withME e hu) hok.withME fun q hq => ?_
  obtain ⟨U, V, f, h1, h2⟩ := h q hq
  refine ⟨U, V, f, ?_, ?_⟩
  · exact (Model.bind_tv_withME e hu _).trans h1
  · exact (Model.bind_tv_withME e hu _).trans h2

end Shape

end SymPlGH.Decision.Compile.Bal
