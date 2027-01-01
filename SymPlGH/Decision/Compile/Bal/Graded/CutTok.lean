module

public import SymPlGH.Decision.Compile.Bal.Graded.BrIn
public import SymPlGH.Decision.Spaces.Graded.GCut

/-!
# The forms of the cuts and blocks of the bridges

Section 44: for a path `X : i → j`, `L(X) = D'_i X D_j` over the chosen origins, with supports `o(i), o(j)`,
and `L(f) = 1_{D'_i} f 1_{D_j}`. For composable paths `b_{X,Y} : L(XY) → L(X) L(Y)` inserts `a_j` at the join;
for a nonempty path, `P(X)` is the product of the `L`'s on its individual letters and `J_X : L(X) → P(X)` is
the composite of all inner insertions. Each path block of an original specified map is replaced by
`f̃ = J_Y L(f) J_X^*`.

The forms of `GradForms` for the maps of the cuts, at the bridges listed by a grading part (the codes of `D_i`,
`D'_i` and the slot of `a_i`) and the letters of a problem read by single codes: the joining of the readings of two
letter lists (`appLT`), the insertion of `a_j` at a join (`insT`), all inner insertions along a path given by its
inner indices (`JT`, `pathIdx`) and the block of a map at two paths (`tildeLT`). At bridges and letters read by
the listed codes and slots (`CutRd`, read by the bridge entries as `GradRd.BrgRd.of_cut_rd`) these forms read the maps
of `Cut` (`rd_appLT`, `rd_insT`, `rd_JT`, `rd_tildeLT`), through the readings of `GradReads`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded

/-! ### The forms read the maps of the cuts -/

section Reads

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

variable {κo Λo : Type} {Ro : κo → M.C} {Do : Λo → M.C} (br : Bridges M.d Ro Do)
  (lc : Λo ⊕ κo → ℕ) (idx : br.I → ℕ)

variable (Dt g) in
/-- **Bridges and letters read by the listed codes and slots**, in a model with the facts of the letter table:
every letter of the problem is read by its code, `D_i` and `D'_i` by the codes of the bridge entry of `i`, and
`a_i` by the slot of that entry. -/
structure CutRd : Prop where
  env : BrEnv M Dt g
  letter : ∀ x, M.r.ol (gl Ro Do x) = [lc x]
  letter_good : ∀ x, lc x ≤ nO s g
  D : ∀ i, M.r.ol (br.Db i) = [dC g.brg (idx i)]
  D' : ∀ i, M.r.ol (br.Db' i) = [dPC g.brg (idx i)]
  D_good : ∀ i, dC g.brg (idx i) ≤ nO s g
  D'_good : ∀ i, dPC g.brg (idx i) ≤ nO s g
  a : ∀ i, Rd (brgA (g.brg.getD (idx i) default)) (br.a i)

variable {br lc idx} (H : CutRd Dt g br lc idx)
include H

/-- **Bridges and letters read by the listed codes and slots are read by the bridge entries.** -/
theorem GradRd.BrgRd.of_cut_rd : GradRd.BrgRd M.r (s.mat A) s.rows s.cols VV (nO s g) g.brg br lc idx :=
  ⟨H.env.hV, H.letter, H.letter_good, H.D, H.D', H.D_good, H.D'_good, H.a⟩

/-- Every original letter realizes as a good object. -/
theorem CutRd.good_letter (x : Λo ⊕ κo) : GoodOb M.r (nO s g) (gl Ro Do x) :=
  (GradRd.BrgRd.of_cut_rd H).good_letter x

/-- The source object `D_i` of every bridge index is good. -/
theorem CutRd.good_D (i : br.I) : GoodOb M.r (nO s g) (br.Db i) :=
  (GradRd.BrgRd.of_cut_rd H).good_D i

/-- The target object `D'_i` of every bridge index is good. -/
theorem CutRd.good_D' (i : br.I) : GoodOb M.r (nO s g) (br.Db' i) :=
  (GradRd.BrgRd.of_cut_rd H).good_D' i

/-- The letter list of the realization of a list of original letters is the code list `rlC` of
    their codes. -/
theorem CutRd.ol_realL : ∀ w : List (Λo ⊕ κo),
    M.r.ol (Spaces.Graded.Cut.realL Ro Do w) = rlC (w.map lc) :=
  (GradRd.BrgRd.of_cut_rd H).ol_realL

/-- The realization of every list of original letters is good. -/
theorem CutRd.good_realL : ∀ w : List (Λo ⊕ κo), GoodOb M.r (nO s g) (Spaces.Graded.Cut.realL Ro Do w) :=
  (GradRd.BrgRd.of_cut_rd H).good_realL

/-- The letter list of the cut object `L(w)` between bridge indices `i` and `k` is its code list
    `loC`. -/
theorem CutRd.ol_Lo (w : List (Λo ⊕ κo)) (i k : br.I) :
    M.r.ol (Spaces.Graded.Cut.Lo br w i k) = loC g.brg (w.map lc) (idx i) (idx k) :=
  (GradRd.BrgRd.of_cut_rd H).ol_Lo w i k

/-- The cut object `L(w)` between bridge indices is good. -/
theorem CutRd.good_Lo (w : List (Λo ⊕ κo)) (i k : br.I) :
    GoodOb M.r (nO s g) (Spaces.Graded.Cut.Lo br w i k) :=
  (GradRd.BrgRd.of_cut_rd H).good_Lo w i k

/-- **The joining form reads the joining of the readings of two lists.** -/
theorem CutRd.rd_appLT : ∀ w w' : List (Λo ⊕ κo),
    Rd (appLT VV (w.map lc) (w'.map lc)) (Spaces.Graded.Cut.appL Ro Do w w') :=
  (GradRd.BrgRd.of_cut_rd H).rd_appLT

/-- **The insertion form reads the insertion of `a_j` at a join.** -/
theorem CutRd.rd_insT (w w' : List (Λo ⊕ κo)) (i j k : br.I) :
    Rd (insT VV g.brg (w.map lc) (w'.map lc) (idx i) (idx j) (idx k)) (Spaces.Graded.Cut.ins br w w' i j k) :=
  (GradRd.BrgRd.of_cut_rd H).rd_insT w w' i j k

/-- The realized product word of every path is good. -/
theorem CutRd.good_Pw : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : Spaces.Graded.Cut.Paths br w i k),
    GoodOb M.r (nO s g) (real (Spaces.Graded.Cut.Lc br) (Spaces.Graded.Cut.Pw br w i k p)) :=
  (GradRd.BrgRd.of_cut_rd H).good_Pw

/-- **The form of the inner insertions reads `J` along a path.** -/
theorem CutRd.rd_JT : ∀ (w : List (Λo ⊕ κo)) (i k : br.I) (p : Spaces.Graded.Cut.Paths br w i k),
    Rd (JT VV g.brg (w.map lc) (idx i) (idx k) (pathIdx br idx p)) (Spaces.Graded.Cut.J br w i k p) :=
  (GradRd.BrgRd.of_cut_rd H).rd_JT

/-- **The block form reads the block** of a map between the readings of two lists. -/
theorem CutRd.rd_tildeLT {w w' : List (Λo ⊕ κo)} {i k : br.I} (p : Spaces.Graded.Cut.Paths br w i k)
    (q : Spaces.Graded.Cut.Paths br w' i k)
    {F : Spaces.Graded.Cut.realL Ro Do w ⟶ Spaces.Graded.Cut.realL Ro Do w'} {t : TM} (hF : Rd t F) :
    Rd (tildeLT VV g.brg (w.map lc) (w'.map lc) (idx i) (idx k) (pathIdx br idx p) (pathIdx br idx q) t)
      (Spaces.Graded.Cut.tildeL br p q F) :=
  (GradRd.BrgRd.of_cut_rd H).rd_tildeLT p q hF

end Reads

end SymPlGH.Decision.Compile.Bal.Graded
