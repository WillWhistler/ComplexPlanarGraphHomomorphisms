module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsCloses
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverBareBox
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSbRuns

/-!
# The runs of the shaded doubled leaf: the merged content as a row of steps (Lemma
14.39(d))

Away from the final digon the pipeline of the shaded doubled leaf, from the rotated content of the face `W` and the box
of the closed tree of the leaf (`Record.slBoxR`), writes the merged content of `W` by a juxtaposition and then four
parts: the rotation by the block `V` (one item for each entry, `Record.slNV`), the closings of the block against its
dual, the rotation by the white corner of the hub and the closings of the removed crossings of the hub
(`Record.slRf₃_eq`, `Record.slCl`).

On a record with the program and the expressions of the move, whose two faces hold the rotated content of `W` and the
box and read, for a list of crossings `ps` whose nodes are the nodes of the block, the far sides of the crossings and
then the rest `Sg M'` of `W`, and a part `Cr` and the near sides of the crossings backwards, the merged content is a
row of steps on the target items and the readings (`Record.slMerge_row`): the rotation steps by the block, closings
of the crossings `ps`, the rotation steps by `Sg`, and the closings of the removed crossings of the hub, the merged
content reading `M' Cr Sg` without the removed crossings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Defs

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N : ℕ)

/-- The nodes of the block `V` of the closed tree of the leaf on the regrouped box: the duals of the strings of its
entries, with the program that holds them. -/
def Record.slNV : List ℕ × WordProgram := slRegroupNodes (r.slBoxR ops scale d N).1.program (r.slV d)

/-- The juxtaposition of the rotated content of `W` with the regrouped box. -/
def Record.slRj : Record × BVForm :=
  slJuxtStep ops (r.slBoxR ops scale d N).2
    ({ (r.slBoxR ops scale d N).1 with program := (r.slNV ops scale d N).2 }, (r.slRf₂ ops d).2)

/-- The letters before the block and its dual in the content after the rotation by the block. -/
def Record.slI₀ : ℕ :=
  r.slNX d + (slLetters (r.slRf₂ ops d).1.program (r.slTu₀ d).contour - slLetters (r.slRf₂ ops d).1.program (r.slV d))

theorem Record.slRf₃_eq : r.slRf₃ ops scale d N = slCloseItems (r.slI₀ ops d) ((r.slNV ops scale d N).1.map
    fun q => (q, true)) (slRotItems ops ((r.slNV ops scale d N).1.map fun q => (q, true)) (r.slRj ops scale d N)) := rfl

end Defs

theorem slRegroupNodes_prog : ∀ (ws : WordProgram) (l : List (ℕ × Bool)),
    ∃ more, (slRegroupNodes ws l).2 = ws ++ more
  | ws, [] => ⟨[], by simp [slRegroupNodes]⟩
  | ws, x :: xs => by
    obtain ⟨m₁, h₁⟩ := slNearNode_extends_sl ws x.1 x.2
    obtain ⟨m₂, h₂⟩ := slRegroupNodes_prog (slNearNode ws x.1 x.2).2 xs
    exact ⟨m₁ ++ m₂, by simp only [slRegroupNodes]; rw [h₂, h₁, List.append_assoc]⟩

theorem ItemsMatch.refl : ∀ (X : List RItem), ItemsMatch X X
  | [] => .nil
  | _ :: X => .cons ⟨rfl, rfl⟩ (ItemsMatch.refl X)

theorem sbItemsLen_append_prog {ws : WordProgram} (more : WordProgram) {X : List RItem}
    (h : ∀ x ∈ X, x.node < ws.length) : sbItemsLen (ws ++ more) X = sbItemsLen ws X := by
  unfold sbItemsLen
  congr 1
  exact List.map_congr_left fun x hx => by rw [WordProgram.word_append _ _ (h x hx)]

/-- The scratch record with one face whose content is the carried node, and no other forms. -/
abbrev slOne (rf : Record × BVForm) : Record := Record.slScratch [([], [], 0)] 0 [] rf

theorem slOne_facts {rf : Record × BVForm} (h : rf.2.node < rf.1.exprs.length) :
    (∀ g ∈ (slOne rf).forms, g.node < (slOne rf).exprs.length) ∧ (slOne rf).Found 0 ∧ 0 < (slOne rf).faces.length ∧
      (slOne rf).contentOf 0 = rf.2.node :=
  slScratch_found (by simp) (fun _ h => by cases h) (fun _ h => by cases h) h

theorem slOne_extends {rf : Record × BVForm} {s : Record} (h : rf.1.Extends s) : (slOne rf).Extends s :=
  ⟨h.program, h.exprs⟩

section Row

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The merged content of the shaded doubled leaf as a row of steps** (see the head of the file). -/
theorem Record.slMerge_row (r : Record) (d N : ℕ) {s : Record} {fB fD : ℕ}
    (hp : s.program = (r.slCl ops scale d N).1.program) (he : s.exprs = (r.slCl ops scale d N).1.exprs)
    (hWL : Cat.WordsListed s.program) (hOW : Cat.OldWords s.program) (hwt : s.WellTyped K)
    (hcov : s.Covered Cat K) (hF : Cat.FlatCat) (hB : Backward s.program)
    (hcB : Record.faceContent s fB = (r.slRf₂ ops d).2.node)
    (hcD : Record.faceContent s fD = (r.slBoxR ops scale d N).2.node)
    (hn₂ : (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length)
    (hnD : (r.slBoxR ops scale d N).2.node < (r.slBoxR ops scale d N).1.exprs.length)
    {tB tD : List Item} (hlB : s.exprLegs K (Record.faceContent s fB) = some ([], tB))
    (hlD : s.exprLegs K (Record.faceContent s fD) = some ([], tD))
    {ps : List (ℕ × ℕ)} (hps : ps.map Prod.snd = (r.slNV ops scale d N).1)
    (hnVp : ∀ x ∈ ps, x.2 < (r.slNV ops scale d N).2.length) (hnd : (ps.map Prod.fst).Nodup)
    (hcr : ∀ x ∈ ps, (x.1, x.2) ∈ Record.crossingItems s)
    {Sg M' Cr : List RItem} (hSg : Sg.map RItem.node = (r.slSegR d).map RItem.node)
    (hZn : ∀ x ∈ Sg ++ M' ++ Cr, x.node < (r.slRf₂ ops d).1.program.length)
    (hZk : ∀ x ∈ Sg ++ M' ++ Cr, x.key ∉ ps.map Prod.fst)
    (hi₀ : sbItemsLen (r.slRf₂ ops d).1.program (Sg ++ M' ++ Cr) = r.slI₀ ops d)
    (hcl : SbMergeCloses s (r.slStubsH d) (M' ++ Cr ++ Sg))
    (hmatch : ItemsMatch (M' ++ Cr ++ Sg) (r.slReading₀ d))
    (hits : ∀ x ∈ r.slReading₀ d, x.node < (r.slRf₂ ops d).1.program.length)
    (hstub : ∀ e ∈ r.slStubsH d, e.2.1 < (r.slRf₂ ops d).1.program.length) :
    ∃ (ssV ssC ssS ssH : List MgStep) (v : List Item),
      MgItemsRun Cat s (.tensor (Record.nodeTagged Cat K s (Record.faceContent s fB))
          (Record.nodeTagged Cat K s (Record.faceContent s fD))) (tB ++ tD)
        ((slFarIts ps ++ (Sg ++ M')) ++ (Cr ++ (slNearIts ps).reverse)) (ssV ++ ssC ++ ssS ++ ssH)
        (Record.nodeTagged Cat K s (r.slCl ops scale d N).2.1.node) v
        (stubsFilter (r.slStubsH d) (M' ++ Cr ++ Sg)) ∧
      s.exprLegs K (r.slCl ops scale d N).2.1.node = some ([], v) ∧
      (∀ st ∈ ssV, st.close = none) ∧ (∀ st ∈ ssS, st.close = none) ∧
      ssC.map MgStep.key = ps.map Prod.fst ∧ ssH.map MgStep.key = (r.slStubsH d).map Prod.fst ∧
      (∀ st ∈ ssC, ∃ e ∈ ps, st.key = e.1 ∧ st.node = e.2 ∧ ∃ tt, st.close = some tt ∧
        tt.2.1 = (Cat.flatAddr s.program e.2, true) ∧ e.2 < s.program.length) ∧
      (∀ st ∈ ssH, ∃ e ∈ r.slStubsH d, st.key = e.1 ∧ st.node = e.2.1 ∧ ∃ tt, st.close = some tt ∧ ∃ p₀ : ℕ,
        tt.2.1 = (Cat.flatAddr s.program p₀, true) ∧ p₀ < s.program.length ∧ (p₀ = e.2.1 ∧ e.2.2 = true ∨
          e.2.2 = false ∧ s.program[p₀]? = some (.dual e.2.1) ∧ (r.slRf₄ ops scale d N).1.program.length ≤ p₀)) ∧
      ssH.Pairwise (fun st st' => ∀ (tt tt' : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) (p₁ p₂ : ℕ),
        st.close = some tt → st'.close = some tt' → tt.2.1 = (Cat.flatAddr s.program p₁, true) →
        tt'.2.1 = (Cat.flatAddr s.program p₂, true) → p₁ < s.program.length → p₂ < s.program.length →
        (r.slRf₂ ops d).1.program.length ≤ p₁ → p₁ ≠ p₂) ∧
      (∃ more, s.program = (r.slRf₄ ops scale d N).1.program ++ more ∧ ∀ w ∈ more, ∃ a, w = .dual a) ∧
      (r.slRf₂ ops d).1.program.length ≤ (r.slNV ops scale d N).2.length ∧
      (r.slNV ops scale d N).2.length ≤ (r.slRf₄ ops scale d N).1.program.length := by
  set rf₂ := r.slRf₂ ops d with hrf₂
  set rbo := r.slBoxR ops scale d N with hrbo
  set nV := r.slNV ops scale d N with hnV
  set rj := r.slRj ops scale d N with hrj
  set Vs := nV.1.map fun q => (q, true) with hVs
  set rr := slRotItems ops Vs rj with hrr
  set rf₃ := r.slRf₃ ops scale d N with hrf₃
  set rf₄ := r.slRf₄ ops scale d N with hrf₄
  set cl := r.slCl ops scale d N with hcl'
  set ws := rf₂.1.program with hws
  have hVsps : Vs = ps.map fun x => (x.2, true) := by rw [hVs, ← hps, List.map_map]; rfl
  -- the stages extend one another
  have E₂B : rf₂.1.Extends rbo.1 :=
    slExt_trans (slBoxOf_ext ops scale _ _ _ _) (slExt_trans (slRegroup_ext _ _)
      (slExt_trans (slCupChain_ext _ _ _) (slRegroupOut_ext _ _ _)))
  obtain ⟨mV, hmV⟩ := slRegroupNodes_prog rbo.1.program (r.slV d)
  have EBV : rbo.1.Extends ({ rbo.1 with program := nV.2 } : Record) := extends_program_sl rbo.1 ⟨mV, hmV⟩
  obtain ⟨J₁, J₂, J₃⟩ := slJuxtStep_expAt (Cat := Cat) (K := K) ops rbo.2
    (rf := (({ rbo.1 with program := nV.2 } : Record), rf₂.2))
    (show rf₂.2.node < rbo.1.exprs.length from lt_of_lt_of_le hn₂ E₂B.length_le) hnD
  have Ejr : rj.1.Extends rr.1 := slRotItems_extends ops Vs rj
  have hrr₃ : rf₃ = slCloseItems (r.slI₀ ops d) Vs rr := rfl
  have E₃₄ : rf₃.1.Extends rf₄.1 := slRotItems_extends ops _ rf₃
  have hcl₄ : cl = slStubCloses (r.slStubsH d) (r.slReading₀ d) rf₄ := rfl
  -- the programs
  obtain ⟨mB, hmB⟩ := E₂B.program
  have hnV2 : nV.2 = ws ++ (mB ++ mV) := by rw [show nV.2 = rbo.1.program ++ mV from hmV, hmB, List.append_assoc]
  obtain ⟨mj, hmj⟩ := J₁.program
  obtain ⟨mr, hmr⟩ := Ejr.program
  have hrrp : rr.1.program = nV.2 ++ (mj ++ mr) := by
    rw [hmr, show rj.1.program = nV.2 ++ mj from hmj, List.append_assoc]
  have hlen₂ : ws.length ≤ nV.2.length := by rw [hnV2, List.length_append]; omega
  have hcls : cl.1.Extends s := ⟨⟨[], by rw [hp]; simp⟩, ⟨[], by rw [he]; simp⟩⟩
  -- the closings of the block on the scratch record
  set Z := Sg ++ M' ++ Cr with hZ
  have hZ₀ : sbItemsLen nV.2 Z = r.slI₀ ops d := by
    rw [hnV2, sbItemsLen_append_prog _ hZn, hi₀]
  have hrr₁ : rr.2.node < rr.1.exprs.length :=
    (slRotItems_scratchOK (forms₀ := []) ops Vs rj (fun _ h => by cases h) (fun _ h => by cases h) J₂).2.2
  have I₃ : slOne rf₃ = Record.sbCloses nV.2 0 (slCloseList ps) (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ [])
      (slOne rr) := by
    rw [hrr₃, hVsps]
    exact slCloseItems_scratch (by simp) nV.2 (r.slI₀ ops d) Z hZ₀ ps [] rr (fun _ h => by cases h)
      (fun _ h => by cases h) ⟨_, hrrp⟩ hnVp hnd hZk (fun _ h => by cases h)
  obtain ⟨hn₃r, hF₃r, hfl₃r, hc₃r⟩ := slOne_facts hrr₁
  have A₃ := Record.FaceStepE.sbCloses (Cat := Cat) (K := K) nV.2 0 (slCloseList ps)
    (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ []) hn₃r (fun e he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      show x.2 < rr.1.program.length
      rw [hrrp, List.length_append]; have := hnVp x hx; omega)
  rw [← I₃] at A₃
  have Err₃ : rr.1.Extends rf₃.1 := ⟨A₃.ext.program, A₃.ext.exprs⟩
  have hrf₃n : rf₃.2.node < rf₃.1.exprs.length := by
    have := A₃.nodes rf₃.2 (by simp [Record.slScratch]); exact this
  -- the rotation by the white corner of the hub on the scratch record
  set its₄ := ((r.slSegR d).map r.slItemFlag).map fun x => Item.node x.1 x.2 with hits₄
  have I₄ : slOne rf₄ = Record.rotItems ops 0 its₄ (slOne rf₃) :=
    slRotItems_scratch ops (by simp) _ rf₃ (fun _ h => by cases h) (fun _ h => by cases h)
  have hrf₄n : rf₄.2.node < rf₄.1.exprs.length :=
    (slRotItems_scratchOK (forms₀ := []) ops _ rf₃ (fun _ h => by cases h) (fun _ h => by cases h) hrf₃n).2.2
  -- the closings of the removed crossings on the scratch record
  obtain ⟨m₃, hm₃⟩ := Err₃.program
  obtain ⟨m₄, hm₄⟩ := E₃₄.program
  have hrf₄p : rf₄.1.program = ws ++ (mB ++ mV ++ mj ++ mr ++ m₃ ++ m₄) := by
    rw [hm₄, hm₃, hrrp, hnV2]; simp [List.append_assoc]
  have Icl : slOne (cl.1, cl.2.1) = Record.sbCloses ws 0 (r.slStubsH d) (r.slReading₀ d) (slOne rf₄) := by
    rw [hcl₄]
    exact slStubCloses_scratch (by simp) ws _ _ rf₄ (fun _ h => by cases h) (fun _ h => by cases h) ⟨_, hrf₄p⟩ hits
  obtain ⟨hn₄r, hF₄r, hfl₄r, hc₄r⟩ := slOne_facts hrf₄n
  have A₄ := Record.FaceStepE.sbCloses (Cat := Cat) (K := K) ws 0 (r.slStubsH d) (r.slReading₀ d) hn₄r
    (fun e he => by
      show e.2.1 < rf₄.1.program.length
      rw [hrf₄p, List.length_append]; have := hstub e he; omega)
  rw [← Icl] at A₄
  have E₄cl : rf₄.1.Extends cl.1 := ⟨A₄.ext.program, A₄.ext.exprs⟩
  have E₄s : rf₄.1.Extends s := slExt_trans E₄cl hcls
  have E₃s : rf₃.1.Extends s := slExt_trans E₃₄ E₄s
  have Errs : rr.1.Extends s := slExt_trans Err₃ E₃s
  have Ejs : rj.1.Extends s := slExt_trans Ejr Errs
  -- the two contents before the juxtaposition
  obtain ⟨xB, hxB⟩ := Record.plusAt_some hWL hOW hwt hcov hlB
  obtain ⟨xD, hxD⟩ := Record.plusAt_some hWL hOW hwt hcov hlD
  have eB := nodeTagged_of_plusAt Cat K hxB
  have eD := nodeTagged_of_plusAt Cat K hxD
  have XB : Record.ExpAt Cat K s rf₂.2.node xB tB := by rw [← hcB]; exact ⟨hxB, hlB⟩
  have XD : Record.ExpAt Cat K s rbo.2.node xD tD := by rw [← hcD]; exact ⟨hxD, hlD⟩
  have hJ : Record.ExpAt Cat K s rj.2.node (.tensor xB xD) (tB ++ tD) := J₃ s Ejs hwt xB tB xD tD XB XD
  -- the rotation by the block
  obtain ⟨hn₁r, hF₁r, hfl₁r, hc₁r⟩ := slOne_facts (rf := rj) J₂
  have Irr : Record.rotItems ops 0 (Vs.map fun x => Item.node x.1 x.2) (slOne rj) = slOne rr :=
    (slRotItems_scratch ops (by simp) Vs rj (fun _ h => by cases h) (fun _ h => by cases h)).symm
  have hF₁ : List.Forall₂ (fun it a => ∃ b, it = Item.node a.node b) (Vs.map fun x => Item.node x.1 x.2)
      (slFarIts ps) := by
    rw [hVsps, List.map_map]
    unfold slFarIts
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.mpr fun x _ => ⟨true, rfl⟩
  obtain ⟨ssV, x₁, t₁, run₁, hx₁, hnone₁⟩ := Record.sbRotRun ops hwt rfl (slFarIts ps)
    ((Sg ++ M') ++ (Cr ++ (slNearIts ps).reverse)) _ (slOne rj) _ _ hF₁
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      show x.2 < rj.1.program.length
      rw [show rj.1.program = nV.2 ++ mj from hmj, List.length_append]; have := hnVp x hx; omega)
    hn₁r hF₁r hfl₁r (by rw [Irr]; exact slOne_extends Errs) (by rw [hc₁r]; exact hJ)
  rw [Irr, hc₃r] at hx₁
  -- the closings of the block
  have hX₂ : (Sg ++ M') ++ (Cr ++ (slNearIts ps).reverse) ++ slFarIts ps =
      Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ [] := by simp [hZ, List.append_assoc]
  rw [hX₂] at run₁
  obtain ⟨hmc, hsf⟩ := sbMergeCloses_nested s Z ps [] hnd hZk (fun _ h => by cases h) hcr
  have hws₂ : ∃ more, s.program = nV.2 ++ more := by
    obtain ⟨m', hm'⟩ := Errs.program; exact ⟨mj ++ mr ++ m', by rw [hm', hrrp, List.append_assoc]⟩
  have hitsX : ∀ x ∈ Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ [], x.node < nV.2.length := by
    intro x hx
    simp only [List.append_nil, List.mem_append, List.mem_reverse] at hx
    rcases hx with (hx | hx) | hx
    · exact lt_of_lt_of_le (hZn x hx) hlen₂
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hnVp y hy
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hnVp y hy
  obtain ⟨ssC, x₂, t₂, run₂, hx₂, hkeysC, hinfoC, -⟩ := Record.sbCloseRun hwt rfl hF hB nV.2 hws₂ (slCloseList ps)
    _ _ (slOne rr) x₁ t₁ hmc (ItemsMatch.refl _) hitsX
    (fun e he => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he; exact hnVp x hx) ⟨_, hrrp⟩ hn₃r hF₃r hfl₃r
    (by rw [← I₃]; exact slOne_extends E₃s) (by rw [hc₃r]; exact hx₁)
  rw [← I₃, (slOne_facts hrf₃n).2.2.2] at hx₂
  rw [hsf] at run₂
  -- the rotation by the white corner of the hub
  have hF₃ : List.Forall₂ (fun it a => ∃ b, it = Item.node a.node b) its₄ Sg := by
    rw [hits₄, List.map_map]
    have key : ∀ (L A : List RItem), A.map RItem.node = L.map RItem.node →
        List.Forall₂ (fun it a => ∃ b, it = Item.node a.node b) (L.map ((fun x => Item.node x.1 x.2) ∘ r.slItemFlag)) A
    · intro L
      induction L with
      | nil => intro A hA; rw [List.map_nil, List.map_eq_nil_iff.mp hA]; exact .nil
      | cons l L ih =>
        intro A hA
        cases A with
        | nil => simp at hA
        | cons a A =>
          simp only [List.map_cons, List.cons.injEq] at hA
          refine .cons ⟨(r.slItemFlag l).2, ?_⟩ (ih A hA.2)
          simp only [Function.comp_apply]; rw [Record.slItemFlag_node, hA.1]
    exact key _ _ hSg
  obtain ⟨hn₃', hF₃', hfl₃', hc₃'⟩ := slOne_facts hrf₃n
  obtain ⟨ssS, x₃, t₃, run₃, hx₃, hnone₃⟩ := Record.sbRotRun ops hwt rfl Sg (M' ++ Cr) its₄ (slOne rf₃) _ _ hF₃
    (fun a ha => lt_of_lt_of_le (lt_of_lt_of_le (hZn a (by rw [hZ]; simp [ha])) hlen₂)
      (by show nV.2.length ≤ rf₃.1.program.length
          rw [hm₃, hrrp, List.length_append, List.length_append]; omega))
    hn₃' hF₃' hfl₃' (by rw [← I₄]; exact slOne_extends E₄s) (by rw [hc₃']; exact hx₂)
  rw [← I₄, hc₄r] at hx₃
  -- the closings of the removed crossings
  have hws₄ : ∃ more, s.program = ws ++ more := by
    obtain ⟨m', hm'⟩ := E₄s.program; exact ⟨_, by rw [hm', hrf₄p, List.append_assoc]⟩
  obtain ⟨ssH, x₄, v, run₄, hx₄, hkeysH, hinfoH, hpairH⟩ := Record.sbCloseRun hwt rfl hF hB ws hws₄ (r.slStubsH d)
    (M' ++ Cr ++ Sg) (r.slReading₀ d) (slOne rf₄) x₃ t₃ hcl hmatch hits hstub ⟨_, hrf₄p⟩ hn₄r hF₄r hfl₄r
    (by rw [← Icl]; exact slOne_extends hcls) (by rw [hc₄r]; exact hx₃)
  rw [← Icl] at hx₄
  have hcln : (slOne (cl.1, cl.2.1)).contentOf 0 = cl.2.1.node := slScratch_contentOf (by simp)
  rw [hcln] at hx₄
  have ez : Record.nodeTagged Cat K s cl.2.1.node = x₄ := nodeTagged_of_plusAt Cat K hx₄.1
  have run₃' : MgItemsRun Cat s x₂ t₂ (Z ++ []) ssS x₃ t₃ (M' ++ Cr ++ Sg) := by
    have := run₃; simpa [hZ, List.append_assoc] using this
  obtain ⟨mD, hmD, hdD⟩ := Record.sbCloses_duals ws 0 (r.slStubsH d) (r.slReading₀ d) (slOne rf₄)
  rw [← Icl] at hmD
  refine ⟨ssV, ssC, ssS, ssH, v, ?_, hx₄.2, hnone₁, hnone₃, ?_, hkeysH, ?_, hinfoH, hpairH,
    ⟨mD, by rw [hp]; exact hmD, hdD⟩, hlen₂, by rw [hrf₄p, hnV2]; simp [List.length_append]⟩
  · rw [eB, eD, ez]
    have run₁' : MgItemsRun Cat s (.tensor xB xD) (tB ++ tD) ((slFarIts ps ++ (Sg ++ M')) ++
        (Cr ++ (slNearIts ps).reverse)) ssV x₁ t₁ (Z ++ (slNearIts ps).reverse ++ slFarIts ps ++ []) := by
      simpa [List.append_assoc] using run₁
    exact ((run₁'.append run₂).append run₃').append run₄
  · rw [hkeysC]; simp [slCloseList]
  · intro st hst
    obtain ⟨e, he, h1, h2, tt, h3, p₀, h4, h5, h6⟩ := hinfoC st hst
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    rcases h6 with ⟨rfl, -⟩ | ⟨h7, -⟩
    · exact ⟨x, hx, h1, h2, tt, h3, h4, h5⟩
    · cases h7

end Row

end SymPlGH.Paper.Section14Record
