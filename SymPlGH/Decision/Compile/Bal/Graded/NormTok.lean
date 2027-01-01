module

public import SymPlGH.Decision.Compile.Bal.Graded.CutTok
public import SymPlGH.Decision.Spaces.Graded.GLiftIn

/-!
# The normal shape of a word of input letters and the answer test of a block

Section 44 (for words of unequal grade the answer is zero; at equal grade it is the space of `f` with
`L_Y f L_X^*` admissible, for any chosen complete reductions, using the embeddings of the input objects into
sums of mixed words) with Theorem 44.4 (for each pair at the new input letters, at equal grade, the strings
are reduced by the same procedure and the comparison maps are listed at the outputs; at unequal grade the
proposed answer is zero; every block is taken when there are sums).

The forms of `GradForms` on the right-nested words of input letters given by lists of entries of the grading part
(the string `nsL`, the letter list `noL` of the presented object and its presenting maps `noJ`, the slide of a wrap
`wrapOT`, the normal shape of a product `sigmaNT` and of a word `nmapT`) read the input letters of passing grading
data, through the readings of `GradReads`. The answer test of a map between two such words (`ansTestOf`): at equal
irreducible strings of the first-rule procedure, the bent conjugate of the normal form by the two complete
reductions read in every block (the memberships to witness); at unequal strings, the membership saying that the map
is zero. A passing answer test gives an answer (`ans_of_test`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

/-! ### The forms read the normal shapes -/

noncomputable section

section Reads

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

namespace BrAll

variable (Z : BrAll M Dt g)

/-- **The slide form of a wrap reads the slide** `GStrand.wrapO A 𝟙`. -/
theorem rd_wrapOT (u : List (GLetter Z.Φ.n)) {X Y : M.C} (gX : GoodOb M.r (nO s g) X)
    (gY : GoodOb M.r (nO s g) Y) {lX lY : List ℕ} (hX : M.r.ol X = lX) (hY : M.r.ol Y = lY) :
    Rd (wrapOT VV g.lets (u.map (cl Z.Φ)) lX lY) ((Spaces.Graded.strS Z.ltr u).wrapO X (𝟙 (X ⊗ Y))) :=
  (GradRd.LetRd.ofBrAll Z).rd_wrapOT u gX gY hX hY

/-- **The form of the normal shape of a product reads it** (`sigmaN`). -/
theorem rd_sigmaNT (P P' : PObj (genWordCat M.d Dt.G)) (x x' : List (GLetter Z.Φ.n))
    (gP : GoodOb M.r (nO s g) P.X) (gP' : GoodOb M.r (nO s g) P'.X) {lProgram lP' : List ℕ} (hP : M.r.ol P.X = lProgram)
    (hP' : M.r.ol P'.X = lP') :
    Rd (sigmaNT VV g.lets lProgram lP' (x.map (cl Z.Φ)) (x'.map (cl Z.Φ))) (sigmaN Z.ltr P P' x x') :=
  (GradRd.LetRd.ofBrAll Z).rd_sigmaNT P P' x x' gP gP' hP hP'

section Inputs

variable (HA : ∀ a ∈ g.ans, AnsH M g a) (Zo : Fin g.ans.length → M.C) (hZo : ∀ i, M.r.ol (Zo i) = (aE i).1)
  (hO : OverlapTests Z.rules)

/-- **The string of a word of input letters** read as codes. -/
theorem nstr_inWord : ∀ es : List (Fin g.ans.length),
    (nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es)).map
      (cl Z.Φ) = nsL g.fac g.ans (es.map Fin.val) :=
  (GradRd.InRd.ofBrAll Z HA Zo hZo hO).nstr_inWord

/-- **The presented object of a word of input letters**: its letter list, and it is read by letters of the
table. -/
theorem ol_nobj : ∀ es : List (Fin g.ans.length), es ≠ [] →
    M.r.ol (nobj (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
        (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es)).X = noL VV g.lets g.fac g.ans (es.map Fin.val) ∧
      GoodOb M.r (nO s g) (nobj (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
        (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es)).X :=
  (GradRd.InRd.ofBrAll Z HA Zo hZo hO).ol_nobj (GradRd.LetRd.ofBrAll Z)

/-- **The normal-shape form reads the normal shape of a word of input letters.** -/
theorem rd_nmapT : ∀ es : List (Fin g.ans.length), es ≠ [] →
    Rd (nmapT VV g.lets g.fac g.ans (es.map Fin.val))
      (nmap (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es)) :=
  (GradRd.InRd.ofBrAll Z HA Zo hZo hO).rd_nmapT (GradRd.LetRd.ofBrAll Z)

/-- **The flat presentation of the presented object of a word of input letters**: `A_Z`, then the right-nested
wrap of the flat presentation of the rest. -/
abbrev flatNobj (es : List (Fin g.ans.length)) :
    Pres (genWordCat M.d Dt.G) (nobj (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
      (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es)).X :=
  GradRd.flatNobj (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es

/-- The flat presentation is equivalent to the presentation of the object. -/
theorem flatNobj_sim : ∀ es : List (Fin g.ans.length),
    PSim (nobj (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) es)).pres
      (Z.flatNobj HA Zo hZo hO es) :=
  GradRd.flatNobj_sim (Z.checks hO) (Z.inputsOn HA Zo hZo hO)

/-- **The presenting-map forms read the summands of the flat presentation.** -/
theorem rd_noJ : ∀ (es : List (Fin g.ans.length)) (q : (Z.flatNobj HA Zo hZo hO es).ι),
    ∃ t ∈ noJ VV g.lets g.wraps g.fac g.ans (es.map Fin.val), Rd t ((Z.flatNobj HA Zo hZo hO es).j q) :=
  fun es q => ((GradRd.InRd.ofBrAll Z HA Zo hZo hO).rd_noJ (GradRd.LetRd.ofBrAll Z) es q).exact

/-- **A passing answer test gives an answer** (Section 44): a map between two words of input letters read by a
form whose answer test passes is an answer. -/
theorem ans_of_test {eX eY : List (Fin g.ans.length)} (hX : eX ≠ []) (hY : eY ≠ []) {f : TM}
    {φ : mreal (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX) ⟶
      mreal (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eY)}
    (hφ : Rd f φ)
    (hm : ∀ m ∈ (ansTestOf VV g.lets g.wraps g.rules g.fac g.ans (eX.map Fin.val) (eY.map Fin.val) f).1,
      witnessed s g m = true)
    (hi : ∀ e ∈ (ansTestOf VV g.lets g.wraps g.rules g.fac g.ans (eX.map Fin.val) (eY.map Fin.val) f).2,
      IdHolds (s.mat A) s.rows s.cols e) :
    φ ∈ Ans (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX)
      (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eY) := by
  have ex := Z.nstr_inWord HA Zo hZo hO eX
  have ey := Z.nstr_inWord HA Zo hZo hO eY
  unfold ansTestOf at hm hi
  rw [← ex, ← ey] at hm hi
  by_cases hxy : (reducePath g.fac ((nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
      (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX)).map (cl Z.Φ))).2 =
      (reducePath g.fac ((nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
      (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eY)).map (cl Z.Φ))).2
  · rw [ite_eq_left hxy] at hm
    obtain ⟨PM, hPMc, hPMe⟩ := Z.exists_path_from
      (nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX))
    obtain ⟨PL, hPLc, hPLe⟩ := Z.exists_path_from
      (nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eY))
    have hlast : PL.last = PM.last :=
      List.map_injective_iff.2 (cl_injective Z.Φ) (by rw [← hPLe, ← hPMe, hxy])
    have hirr : Z.Φ.Irreducible PM.last := by
      obtain ⟨w', hw1, -, hw3⟩ := reducePath_spec Z.Φ
        (nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX))
      rw [Z.hΦ, hPMe] at hw1
      rw [List.map_injective_iff.2 (cl_injective Z.Φ) hw1]
      exact hw3
    have hgr : Z.Φ.grade (nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
        (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX)) = Z.Φ.grade (nstr (Z.checks hO)
        (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eY)) := by
      rw [Z.Φ.reduce_grade (SPath.rtg PM), Z.Φ.reduce_grade (SPath.rtg PL), hlast]
    rw [ans_iff_exists _ hgr]
    refine ⟨PL, PM, PM.last, hlast, rfl, hirr, ?_⟩
    simp only [] at hm
    rw [hPMe, ← hPMc, ← hPLc] at hm
    -- the readings of the forms
    obtain ⟨L1, L2, L3⟩ := Z.rd_pathT PL
    obtain ⟨M1, M2, M3⟩ := Z.rd_pathT PM
    obtain ⟨oX, gX⟩ := Z.ol_nobj HA Zo hZo hO eX hX
    obtain ⟨oY, gY⟩ := Z.ol_nobj HA Zo hZo hO eY hY
    obtain ⟨hv1, -, gv, -, -, -⟩ := rd_strand Z.E Z.Φ Z.HL PM.last
    have gM := Z.good_obj PM
    have gL := Z.good_obj PL
    have hnf := Reads.tcomp (Reads.tadj (Z.rd_nmapT HA Zo hZo hO eX hX))
      (Reads.tcomp hφ (Z.rd_nmapT HA Zo hZo hO eY hY))
    have c1 := Reads.tassoc' Z.E.hV gX gM gv oX M3.symm hv1
    obtain ⟨-, -, gxs, -, -, -⟩ := rd_strand Z.E Z.Φ Z.HL
      (nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO) (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX))
    have c2 := Reads.twl' Z.E.hV gX oX (Reads.tadj (Z.rd_mapTo PM rfl M1)) gxs
    have c4 := Reads.twl' Z.E.hV gY oY (Z.rd_mapTo PL hlast L1) (gL.tensor gv)
    have c5 := Reads.tassoc_i' Z.E.hV gY gL gv oY L3.symm hv1
    have hc := Reads.tcomp c1 (Reads.tcomp c2 (Reads.tcomp hnf (Reads.tcomp c4 c5)))
    have oA : M.r.ol ((nobj (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
        (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX)).X ⊗ (PM.obj Z.rules).X) =
        noL VV g.lets g.fac g.ans (eX.map Fin.val) ++ (pathT VV g.lets g.wraps g.rules g.fac (codesOf PM)
          ((nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
            (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX)).map (cl Z.Φ))).2.2 := by
      rw [M.r.ol_tensor, oX, M3]
    have hb := Z.rd_bendT PM.last (gX.tensor gM) (gY.tensor gL) oA hc
    have hJ : ∀ p : ((Z.flatNobj HA Zo hZo hO eX).obj.tensor (Z.flatPath PM).obj).ι, ∃ t ∈ pairsT VV
        (noJ VV g.lets g.wraps g.fac g.ans (eX.map Fin.val))
        (pathT VV g.lets g.wraps g.rules g.fac (codesOf PM) ((nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
          (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eX)).map (cl Z.Φ))).2.1,
        Rd t (((Z.flatNobj HA Zo hZo hO eX).obj.tensor (Z.flatPath PM).obj).j p) := fun p => by
      obtain ⟨t1, h1, r1⟩ := Z.rd_noJ HA Zo hZo hO eX p.1
      obtain ⟨t2, h2, r2⟩ := M2 p.2
      exact ⟨_, mem_pairsT h1 h2, Reads.ttens Z.E.hV r1 r2 (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)⟩
    have hY' : ∀ p : (((Z.flatNobj HA Zo hZo hO eY).obj.tensor (Z.flatPath PL).obj).tensor
        (Z.flatPv PM.last).obj).ι, ∃ t ∈ pairsT VV (pairsT VV (noJ VV g.lets g.wraps g.fac g.ans (eY.map Fin.val))
        (pathT VV g.lets g.wraps g.rules g.fac (codesOf PL) ((nstr (Z.checks hO) (Z.inputsOn HA Zo hZo hO)
          (inWord (Z.checks hO) (Z.inputsOn HA Zo hZo hO) eY)).map (cl Z.Φ))).2.1)
        (pvT VV g.lets g.wraps (PM.last.map (cl Z.Φ))),
        Rd t ((((Z.flatNobj HA Zo hZo hO eY).obj.tensor (Z.flatPath PL).obj).tensor (Z.flatPv PM.last).obj).j p) :=
      fun p => by
        obtain ⟨t1, h1, r1⟩ := Z.rd_noJ HA Zo hZo hO eY p.1.1
        obtain ⟨t2, h2, r2⟩ := L2 p.1.2
        obtain ⟨t3, h3, r3⟩ := Z.rd_pvT PM.last p.2
        exact ⟨_, mem_pairsT (mem_pairsT h1 h2) h3, Reads.ttens Z.E.hV
          (Reads.ttens Z.E.hV r1 r2 (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)) r3
          (good_greal Z.E.hsym _) (good_greal Z.E.hsym _)⟩
    have hmem := mem_of_witnessed Z.E hJ hY' hb hm
    have s1 := PSim.tens (Z.flatNobj_sim HA Zo hZo hO eX) (Z.flatPath_sim PM)
    have s2 := PSim.tens (PSim.tens (Z.flatNobj_sim HA Zo hZo hO eY) (Z.flatPath_sim PL)) (Z.flatPv_sim PM.last)
    exact Mem.sim_tgt s2.symm (Mem.sim_src s1.symm hmem)
  · rw [ite_eq_right hxy] at hi
    have h0 := eq_zero_of_zeroId hφ (hi _ (List.mem_singleton_self _))
    rw [h0]
    exact ans_zero

end Inputs

end BrAll

end Reads

end

end SymPlGH.Decision.Compile.Bal.Graded
