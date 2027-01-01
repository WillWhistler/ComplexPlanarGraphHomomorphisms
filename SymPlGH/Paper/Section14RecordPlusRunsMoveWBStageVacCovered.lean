module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvStage
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCovered
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Covered

/-!
# The vacuum step keeps the record covered (Theorem 14.10, proof of Lemma 14.23)

Every step of the vacuum step appends nodes to the program and to the expressions (`Record.vacFull`). Following the
steps against the record `F` after the vacuum step, every expression of a step is covered over the program of `F`
(`VacCovIn`): the old ones through the growth of the program (`PlusCatalogue.nodeCovered_ext`), the nodes of the
emitted vector of the disk (the base vector of the right wire, or the box `1`), the transports of the rotations
(`PlusCatalogue.RotCovered`), and the base vector `β_N` and the gathering map of the juxtaposition
(`PlusCatalogue.FormsCovered`); the other new nodes refer only to the program. So the vacuum step keeps the record
covered (`vacFull_covered`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **A step of the vacuum step covered against the record `F`**: it extends to `F`, every expression is covered over
the program of `F`, and the form has bank wires. -/
structure VacCovIn (Cat : PlusCatalogue Pd) (K : RecordKit) (F : Record) (rf : Record × BVForm) : Prop where
  ext : rf.1.Extends F
  cov : ∀ e ∈ rf.1.exprs, Cat.NodeCovered F.program K e
  right : OptBank (fun s b => K.bank s (K.wire b)) true rf.2.right
  left : OptBank (fun s b => K.bank s (K.wire b)) false rf.2.left

theorem vacExtends_word {s F : Record} (h : s.Extends F) {p : ℕ} (hp : p < s.program.length) :
    F.program.word p = s.program.word p := by
  obtain ⟨more, hm⟩ := h.program
  rw [hm]; exact word_prefix _ _ _ hp

theorem vacExtends_length {s F : Record} (h : s.Extends F) : s.program.length ≤ F.program.length := by
  obtain ⟨more, hm⟩ := h.program
  rw [hm, List.length_append]; omega

theorem vacLegWord_extends {s F : Record} (h : s.Extends F) {l : List ℕ} (hl : ∀ p ∈ l, p < s.program.length) :
    legWord F.program l = legWord s.program l := by
  obtain ⟨more, hm⟩ := h.program
  rw [hm]; exact legWord_append _ _ _ hl

section Steps

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {F : Record}

/-- **A rotation of the vacuum step keeps the steps covered.** -/
theorem VacCovIn.rot (hrc : Cat.RotCovered K ops) (hon : ∀ p < F.program.length, MagicBlocks.OnWord letters (F.program.word p))
    (r₀ : Record) (Y : List RItem) {rf : Record × BVForm} (h : VacCovIn Cat K F rf)
    (hYn : ∀ it ∈ Y, it.node < rf.1.program.length) (hext : (vacRotStep ops r₀ Y rf).1.Extends F) : VacCovIn Cat K F (vacRotStep ops r₀ Y rf) := by
  by_cases hY : Y = []
  · have e : vacRotStep ops r₀ Y rf = rf := by unfold vacRotStep; simp [hY]
    rw [e]; exact h
  set ch := dualChain r₀ rf.1.program.length Y with hch
  set s₁ := rf.1.vacPushWords ch.1 with hs₁
  have heq := vacRotStep_eq ops r₀ hY rf
  have hpl : (vacRotStep ops r₀ Y rf).1.program = s₁.program := by rw [heq, Record.pushExprs_program]
  have hplt : ch.2 < (vacRotStep ops r₀ Y rf).1.program.length := by
    rw [hpl]
    have := (dualChain_refs r₀ Y rf.1.program.length hYn).2.1 hY
    simp only [hs₁, Record.vacPushWords, List.length_append]; omega
  have hpF : ch.2 < F.program.length := lt_of_lt_of_le hplt (vacExtends_length hext)
  have hwF : F.program.word ch.2 = s₁.program.word ch.2 := by
    rw [vacExtends_word hext hplt, hpl]
  have honQ : MagicBlocks.OnWord letters (s₁.program.word ch.2) := hwF ▸ hon _ hpF
  refine ⟨hext, fun e he => ?_, ?_, ?_⟩
  · rw [heq, Record.pushExprs_exprs] at he
    rcases List.mem_append.mp he with he | he
    · exact h.cov e he
    · simp only [rotateNodes, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · rw [← hwF]; exact rotSideNode_covered ops hrc hpF (hwF ▸ honQ) true _ h.right
      · rw [← hwF]; exact rotSideNode_covered ops hrc hpF (hwF ▸ honQ) false _ h.left
      · exact hrc.1
      · trivial
      · trivial
  · rw [heq]; exact optBank_rotWire ops honQ h.right
  · rw [heq]; exact optBank_rotWire ops honQ h.left

/-- **The juxtaposition with `β_N` keeps the steps covered.** -/
theorem VacCovIn.juxt (hFC : Cat.FormsCovered K ops) {N pA : ℕ} {rf : Record × BVForm} (h : VacCovIn Cat K F rf)
    (hN : K.bank false (K.wire N)) (hpA : pA < rf.1.program.length) (hpw : rf.1.program.word pA = [K.wire N])
    (hext : (vacJuxtStep ops N pA rf).1.Extends F) : VacCovIn Cat K F (vacJuxtStep ops N pA rf) := by
  obtain ⟨he, hp, -, -, h2⟩ := vacJuxtStep_eq ops N pA rf
  set gR := ops.gatherR rf.2.right rf.2.left none (some N) with hgR
  set gL := ops.gatherL rf.2.right rf.2.left none (some N) with hgL
  have hNb : OptBank (fun s b => K.bank s (K.wire b)) false (some N) := fun b hb => by cases hb; exact hN
  have hnone : OptBank (fun s b => K.bank s (K.wire b)) true none := fun b hb => by cases hb
  have bR := ops.gather_bankR _ _ _ _ h.right h.left hnone hNb
  have bL := ops.gather_bankL _ _ _ _ h.right h.left hnone hNb
  set b := rf.1.program.length with hb
  have hwF : ∀ l : List ℕ, (∀ p ∈ l, p < (vacJuxtStep ops N pA rf).1.program.length) →
      legWord F.program l = legWord (vacJuxtStep ops N pA rf).1.program l := fun l hl => vacLegWord_extends hext hl
  have hlenP : (vacJuxtStep ops N pA rf).1.program.length =
      b + ([gR, gL, rf.2.right, rf.2.left].flatMap Option.toList).length := by
    rw [hp, List.length_append, hb]; simp [wireNodes]
  have hsrc : wireAddrs b [gR, gL] ++ wireAddrs (b + (wireAddrs b [gR, gL]).length) [rf.2.right, rf.2.left] =
      wireAddrs b [gR, gL, rf.2.right, rf.2.left] := by
    rw [length_wireAddrs, ← wireAddrs_append]; rfl
  have hall : legWord (vacJuxtStep ops N pA rf).1.program (wireAddrs b [gR, gL, rf.2.right, rf.2.left]) =
      ([gR, gL, rf.2.right, rf.2.left].flatMap Option.toList).map K.wire := by
    rw [hp, ← List.append_nil (rf.1.program ++ _)]
    exact legWord_wireAddrs K _ rf.1.program []
  have hlt : ∀ p ∈ wireAddrs b [gR, gL, rf.2.right, rf.2.left], p < (vacJuxtStep ops N pA rf).1.program.length :=
    fun p hp' => by rw [hlenP]; exact (mem_wireAddrs b _ p hp').2
  have hpA' : pA < (vacJuxtStep ops N pA rf).1.program.length := by rw [hp, List.length_append]; omega
  have hpwJ : (vacJuxtStep ops N pA rf).1.program.word pA = [K.wire N] := by
    rw [hp, word_prefix _ _ _ hpA]; exact hpw
  refine ⟨hext, fun e he' => ?_, ?_, ?_⟩
  · rw [he] at he'
    rcases List.mem_append.mp he' with he' | he'
    · exact h.cov e he'
    simp only [vacJuxtNodes, juxtNodes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (Cat.fixed (ops.baseTag N) (legWord F.program []) (legWord F.program [pA])).isSome
      rw [hwF [pA] (by simpa using hpA')]
      simp only [legWord, List.flatMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpwJ]
      exact hFC.base false N hN
    · show (Cat.fixed (ops.holdTag false N) (legWord F.program [pA]) (legWord F.program [pA])).isSome
      rw [hwF [pA] (by simpa using hpA')]
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpwJ]
      have hg := hFC.gather (holdR false N) (holdL false N) none none
        (optBank_holdR (bank := fun s b => K.bank s (K.wire b)) hN)
        (optBank_holdL (bank := fun s b => K.bank s (K.wire b)) hN) (optBank_none true) (optBank_none false)
      obtain ⟨g1, g2, -⟩ := ops.gather_one false N hN
      rw [g1, g2, baseWordOf_hold, baseWordOf_none_none, List.append_nil] at hg
      unfold KitFormOps.holdTag; exact hg
    · show (Cat.fixed _ (legWord F.program _) (legWord F.program _)).isSome
      have hsplit : wireAddrs b [gR, gL, rf.2.right, rf.2.left] =
          wireAddrs b [gR, gL] ++ wireAddrs (b + (wireAddrs b [gR, gL]).length) [rf.2.right, rf.2.left] := by
        rw [show [gR, gL, rf.2.right, rf.2.left] = [gR, gL] ++ [rf.2.right, rf.2.left] from rfl, wireAddrs_append,
          length_wireAddrs]
      have hsw : legWord (vacJuxtStep ops N pA rf).1.program (wireAddrs b [gR, gL]) = K.baseWordOf gR gL := by
        have h1 := legWord_wireAddrs K [gR, gL] rf.1.program (wireNodes K [rf.2.right, rf.2.left])
        rw [hp, show wireNodes K [gR, gL, rf.2.right, rf.2.left] =
          wireNodes K [gR, gL] ++ wireNodes K [rf.2.right, rf.2.left] by simp [wireNodes], ← List.append_assoc, h1,
          baseWordOf_eq]
      have hw := hall
      rw [hsplit, legWord_append_left, hsw] at hw
      have e₁ : legWord (vacJuxtStep ops N pA rf).1.program
          (wireAddrs (b + (wireAddrs b [gR, gL]).length) [rf.2.right, rf.2.left]) = K.baseWordOf rf.2.right rf.2.left := by
        rw [baseWordOf_eq] at hw ⊢
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append] at hw ⊢
        simpa [List.append_assoc] using hw
      have e₂ : legWord (vacJuxtStep ops N pA rf).1.program [pA] = [K.wire N] := by
        simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, hpwJ]
      have hltS : ∀ p ∈ wireAddrs b [gR, gL], p < (vacJuxtStep ops N pA rf).1.program.length :=
        fun p hp' => hlt p (by rw [hsplit]; exact List.mem_append_left _ hp')
      have hltT : ∀ p ∈ wireAddrs (b + (wireAddrs b [gR, gL]).length) [rf.2.right, rf.2.left] ++ [pA],
          p < (vacJuxtStep ops N pA rf).1.program.length := by
        intro p hp'
        rcases List.mem_append.mp hp' with hp' | hp'
        · exact hlt p (by rw [hsplit]; exact List.mem_append_right _ hp')
        · simp only [List.mem_singleton] at hp'; subst hp'; exact hpA'
      rw [hwF _ hltS, hwF _ hltT, hsw, legWord_append_left, e₁, e₂]
      have := hFC.gather rf.2.right rf.2.left none (some N) h.right h.left hnone hNb
      simpa [RecordKit.baseWordOf] using this
    · trivial
    · trivial
    · trivial
    · trivial
  · rw [h2]; exact bR
  · rw [h2]; exact bL

/-- **The disk step keeps the steps covered**: the nodes of the emitted vector are covered over the program of `F`. -/
theorem VacCovIn.disk (hFC : Cat.FormsCovered K ops) {pA fi : ℕ} {fm f₂ : BVForm} {s : Record}
    (h : VacCovIn Cat K F (s, f₂)) (hpA : pA < s.program.length)
    (hR : OptBank (fun s b => K.bank s (K.wire b)) true fm.right)
    (hext : (vacDiskStep ops ops.unitTag pA fi fm s).Extends F) :
    VacCovIn Cat K F (vacDiskStep ops ops.unitTag pA fi fm s, f₂) := by
  obtain ⟨hp, he, -⟩ := vacDiskStep_parts ops ops.unitTag pA fi fm s
  have hlenF := vacExtends_length hext
  have hlen : (vacDiskStep ops ops.unitTag pA fi fm s).program.length = s.program.length + 1 + fm.right.toList.length := by
    rw [hp]; simp; omega
  refine ⟨hext, fun e he' => ?_, h.right, h.left⟩
  rw [he] at he'
  rcases List.mem_append.mp he' with he' | he'
  · exact h.cov e he'
  cases hr : fm.right with
  | none =>
    rw [hr] at he' hlen
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he'
    simp only [Option.toList_none, List.length_nil, Nat.add_zero] at hlen
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl
    · show pA < F.program.length; omega
    · show s.program.length < F.program.length; omega
    · trivial
    · trivial
    · show (Cat.fixed ops.unitTag (legWord F.program []) (legWord F.program [])).isSome
      simpa [legWord] using hFC.unit
    · trivial
  | some b =>
    rw [hr] at he' hlen
    simp only [vacDiskNodes, List.mem_cons, List.not_mem_nil, or_false] at he'
    simp only [Option.toList_some, List.length_singleton] at hlen
    have hb : K.bank true (K.wire b) := hR b hr
    have hpB : s.program.length + 1 < (vacDiskStep ops ops.unitTag pA fi fm s).program.length := by omega
    have hwB : (vacDiskStep ops ops.unitTag pA fi fm s).program.word (s.program.length + 1) = [K.wire b] := by
      rw [hp, hr]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.singleton_append]
      rw [word_snoc_two']
      simp [WordNode.read]
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (Cat.fixed (ops.holdTag true b) (legWord F.program [s.program.length + 1])
        (legWord F.program [s.program.length + 1])).isSome
      rw [vacLegWord_extends hext (l := [s.program.length + 1]) (by simpa using hpB)]
      simp only [legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, hwB]
      have hg := hFC.gather (holdR true b) (holdL true b) none none
        (optBank_holdR (bank := fun s b => K.bank s (K.wire b)) hb)
        (optBank_holdL (bank := fun s b => K.bank s (K.wire b)) hb) (optBank_none true) (optBank_none false)
      obtain ⟨g1, g2, -⟩ := ops.gather_one true b hb
      rw [g1, g2, baseWordOf_hold, baseWordOf_none_none, List.append_nil] at hg
      unfold KitFormOps.holdTag; exact hg
    · show pA < F.program.length; omega
    · trivial
    · show s.program.length < F.program.length; omega
    · trivial
    · trivial
    · show (Cat.fixed (ops.baseTag b) (legWord F.program []) (legWord F.program [s.program.length + 1])).isSome
      rw [vacLegWord_extends hext (l := [s.program.length + 1]) (by simpa using hpB)]
      simp only [legWord, List.flatMap_nil, List.flatMap_cons, List.append_nil, hwB]
      exact hFC.base true b hb
    · trivial

end Steps

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The vacuum step keeps the record covered** (proof of Lemma 14.23, `The unshaded bigon`). -/
theorem vacFull_covered (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hrc : Cat.RotCovered K ops) (hFC : Cat.FormsCovered K ops)
    (hcov : Record.Covered Cat K r) : Record.Covered Cat K (r.vacFull ops i) := by
  have hS := C.stage
  obtain ⟨-, -, ⟨fm, hfm, hmem, -⟩, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]; exact hcov
  have hSF := vacFull_stageInv C hF hK hdim PL ops hrot M hbl hvac
  set F := r.vacFull ops i with hFdef
  obtain ⟨-, hR, hLb, -⟩ := vac_formParts hS hF hmem
  obtain ⟨-, hR₂, hL₂, -⟩ := vac_formParts hS hF hmem₂
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hYn, -, -, -, -⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  set r₁ := r.vacTrees i (K.wire N) with hr₁
  set r₂ := vacDiskStep ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁ with hr₂
  set Y₁ := (r.vacSplit i (K.wire N)).1
  set Y₂ := (r.vacSplit i (K.wire N)).2
  set rf₁ := vacRotStep ops r Y₁ (r₂, fm₂) with hrf₁
  set rf₂ := vacJuxtStep ops N r.program.length rf₁ with hrf₂
  set rf₃ := vacRotStep ops r Y₂ rf₂ with hrf₃
  have hFe : F = (rf₃.1.vacSetContent (r.vacFaceIdx (r.graph.vacKb i)) rf₃.2.node).vacSetForm fm₂.node rf₃.2 := by
    rw [hFdef, vacFull_eq ops hfm hL hfm₂]; rfl
  have e₃ : rf₃.1.Extends F := by rw [hFe]; exact (vacExt_setContent _ _ _).vacTrans (vacExt_setForm _ _ _)
  have e₂ : rf₂.1.Extends F := (vacExt_rotStep ops r Y₂ rf₂).vacTrans e₃
  have e₁ : rf₁.1.Extends F := (vacExt_juxtStep ops N r.program.length rf₁).vacTrans e₂
  have e₀ : r₂.Extends F := (vacExt_rotStep ops r Y₁ (r₂, fm₂)).vacTrans e₁
  have hp₂ := (vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁).1
  have he₂ := (vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm r₁).2.1
  have e₁₂ : r₁.Extends r₂ := ⟨⟨_, hp₂⟩, ⟨_, he₂⟩⟩
  have eR : r.Extends F := ((vacTrees_extends r i (K.wire N)).vacTrans e₁₂).vacTrans e₀
  have hP := progExt_of_extends Cat hCat hS.backward eR
  have hpA₁ : r.program.length < r₁.program.length := by
    rw [hr₁, vacTrees_program]; rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have hl₁₂ : r₁.program.length ≤ r₂.program.length := by rw [hp₂, List.length_append]; omega
  have hle₁ : r₂.program.length ≤ rf₁.1.program.length := vacExtends_length (vacExt_rotStep ops r Y₁ (r₂, fm₂))
  have C₁ : VacCovIn Cat K F (r₁, fm₂) :=
    ⟨e₁₂.vacTrans e₀, fun e he => PlusCatalogue.nodeCovered_ext Cat hP K hK e (hS.exprsBelow e he) (hcov e he), hR₂,
      hL₂⟩
  have C₂ := C₁.disk ops hFC hpA₁ hR e₀
  have C₃ := C₂.rot ops hrc hSF.programOn r Y₁
    (fun it h => lt_of_lt_of_le (hYn it (List.mem_append_left _ h))
      (show r.program.length ≤ r₂.program.length by omega)) e₁
  have hpw : rf₁.1.program.word r.program.length = [K.wire N] := by
    obtain ⟨m, hm⟩ := ((vacExt_rotStep ops r Y₁ (r₂, fm₂))).program
    obtain ⟨m', hm'⟩ := e₁₂.program
    show rf₁.1.program.word r.program.length = _
    rw [hm, show (r₂, fm₂).1.program = r₂.program from rfl, hm', List.append_assoc, word_prefix _ _ _ hpA₁,
      vacTrees_word_pA]
  have C₄ := C₃.juxt ops hFC hN (show r.program.length < rf₁.1.program.length by omega) hpw e₂
  have C₅ := C₄.rot ops hrc hSF.programOn r Y₂
    (fun it h => lt_of_lt_of_le (hYn it (List.mem_append_right _ h))
      (le_trans (show r.program.length ≤ rf₁.1.program.length by omega)
        (vacExtends_length (vacExt_juxtStep ops N r.program.length rf₁)))) e₃
  intro e he
  rw [hFe] at he
  exact C₅.cov e he

end SymPlGH.Paper.Section14Record
