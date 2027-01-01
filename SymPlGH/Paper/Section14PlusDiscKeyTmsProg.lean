module

public import SymPlGH.Paper.Section14PlusDiscKeyRotProg

/-!
# The choice of a composite and the templates of the keys of a node, as programs (Lemma 14.36)

* `mcompCondP`, `mcompCondP_run`: the choice of a composite of two nodes (no part in the local tensor in the port of
  the second, a cup placeable at every gap of its items) read off the tokens of the symbolic parts of the two nodes;
  `SMCond_iff`: where the symbolic parts spell the parts, it is the choice of the keys (`nodeDiscKeys_mcomp`);
* `keyTmsP`, `keyTmsP_run`: the three templates of a node, from programs of the fixed tokens, of the presence of the
  data of a map of a rotated form and of the choice of a composite;
* `length_keyTms`, `segRefs_keyTms_lt`, `segRefs_keyTms_sum`: the templates of a node are three, refer to earlier
  entries, and to at most one part of each node the node reads.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run notP notP_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run
  wordLens)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run isNatProgram isNatProgram_run
  getDP getDP_run addP addP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg renaming consP → econsP, consP_run → econsP_run

variable {P : PlusData} {Cat : PlusCatalogue P}

/-! ## The choice of a composite -/

section Cond

variable (Cat) (ws : WordProgram)

/-- **The choice of a composite on the symbolic parts**: the disc of the first, the local tensor in the port of the
second with no part, and a cup placeable at every gap of the items `T`. -/
def SMCond (na nb : SNodeParts P) (T : Option (List Item)) : Prop :=
  match na.disc, nb.port, T with
  | some Δ, some t, some T => t.atoms = 0 ∧ sGapsOK Cat ws Δ T = true
  | _, _, _ => False

/-- **The choice of a composite on the parts.** -/
def MCond (na nb : NodeParts P) (T : Option (List Item)) : Prop :=
  match na.disc, nb.port, T with
  | some Δ, some t, some T => t.atoms = 0 ∧ GapsOK Cat ws Δ T
  | _, _, _ => False

variable {Cat ws}

theorem SMCond_iff {na nb : SNodeParts P} {na' nb' : NodeParts P} (ha : NPRel Cat ws na na')
    (hb : NPRel Cat ws nb nb') (T : Option (List Item)) : SMCond Cat ws na nb T ↔ MCond Cat ws na' nb' T := by
  unfold SMCond MCond
  rcases optRel_cases ha.1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, hx⟩
  · rw [h1, h2]
  rcases optRel_cases hb.2.2 with ⟨h3, h4⟩ | ⟨t, t', h3, h4, ht⟩
  · rw [h1, h2, h3, h4]
  rw [h1, h2, h3, h4]
  rcases T with _ | T
  · exact Iff.rfl
  simp only
  rw [atoms_rel ht, sGapsOK_rel hx T]

variable (Cat ws)

/-- **The keys of a composite of two nodes** by the choice on the parts of the two nodes. -/
theorem nodeDiscKeys_mcomp (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
    (legs : ℕ → Option (List Item × List Item)) (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) (env : ℕ → KeyParts) (i a b : ℕ) (cond : Bool)
    (hc : cond = true ↔ MCond Cat ws (penv a) (penv b) ((legs b).map Prod.snd)) :
    nodeDiscKeys Cat ws leg K legs rotD penv env i (.mcomp a b) =
      if cond then KeyParts.ofDisc (env a).disc else KeyParts.comp (env a) (env b) := by
  simp only [nodeDiscKeys]
  unfold MCond at hc
  revert hc
  rcases (penv a).disc with _ | Δ <;> rcases (penv b).port with _ | t <;>
    rcases (legs b).map Prod.snd with _ | T <;> cases cond <;> simp <;> (try intros) <;> simp_all

end Cond

section CondProg

variable (CP : Cat.Programs) (expansion : Program Record WordProgram recordData programBits)

/-- **The choice of a composite, on the tokens of the parts of the two nodes.** -/
def mcompCondP : Program (McIn P) Bool (mcInBits P) BB :=
  let tt : Program (McIn P) (TokParts P × TokParts P) (mcInBits P) _ := projectFirst _ _
  let ta := (projectFirst _ _).comp tt
  let tb := (projectSecond _ _).comp tt
  let rest : Program (McIn P) (Option (List Item × List Item) × (Record × List ℕ)) (mcInBits P) _ :=
    projectSecond _ _
  let lO := (projectFirst OLegsB _).comp rest
  let recP := (projectFirst recordData LNB).comp ((projectSecond OLegsB _).comp rest)
  let lensP := (projectSecond recordData LNB).comp ((projectSecond OLegsB _).comp rest)
  let dO := (projectFirst _ _).comp ta
  let pO := (projectSecond _ _).comp ((projectSecond (optionBitEncoding (dtoksBits P)) _).comp tb)
  let dT := (optionGetD (dtoksBits P) []).comp dO
  let pT := (optionGetD (dtoksBits P) []).comp pO
  let tT := (projectSecond ItemsB ItemsB).comp ((optionGetD LegsB ([], [])).comp lO)
  let gaps := sGapsOKP CP (programP recP) (expansion.comp recP) lensP dT tT
  andP ((optionIsSome _).comp dO) (andP ((optionIsSome _).comp pO)
    (andP ((optionIsSome _).comp lO) (andP (notP (atomTokP pT)) gaps)))

open Classical in
theorem mcompCondP_run (hW : ∀ r, expansion.run r = Cat.plusProgram r.program)
    (r : Record) (na nb : SNodeParts P) (lg : Option (List Item × List Item)) :
    (mcompCondP CP expansion).run
        ((na.toks Cat r.program, nb.toks Cat r.program), (lg, (r, wordLens (Cat.plusProgram r.program)))) =
      decide (SMCond Cat r.program na nb (lg.map Prod.snd)) := by
  unfold mcompCondP SMCond
  simp only [andP_run, notP_run, Program.comp_run, projectFirst_run, projectSecond_run, optionIsSome_run,
    optionGetD_run, SNodeParts.toks]
  rcases hd : na.disc with _ | Δ
  · simp
  rcases hp : nb.port with _ | t
  · simp
  rcases lg with _ | ⟨L, T⟩
  · simp
  rw [sGapsOKP_run CP _ _ _ _ _ _ Δ (by simp [programP_run, hW]) (by simp [programP_run])
    (by simp [programP_run]), atomTokP_run _ _ t (by simp)]
  simp only [Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and, programP_run,
    Program.comp_run, projectFirst_run, projectSecond_run]
  by_cases h1 : t.atoms = 0 <;> by_cases h2 : sGapsOK Cat r.program Δ T = true <;>
    simp [h1, h2, Nat.pos_of_ne_zero]

theorem mcInP_run (i a b : ℕ) (tbl : List (TokParts P)) (c : SDiscCtx) :
    (mcInP (P := P)).run (((i, .mcomp a b), tbl), c) =
      ((tbl.getD a tokNone, tbl.getD b tokNone), (c.legs b, (c.1, c.2.2.2))) := by
  simp only [mcInP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, getDP_run,
    numP_run, envLP_run, ENode.fields, List.getD_cons_zero, List.getD_cons_succ]
  rfl

end CondProg

/-! ## The templates as a program -/

section Tms

variable {X : Type} {eX : BitEncoding X}

/-- The number `3 · n + c`. -/
def refNumP (n : Program X ℕ eX NB) (c : ℕ) : Program X ℕ eX NB := addP (addP n (addP n n)) (constant _ NB c)

@[simp] theorem refNumP_run (n : Program X ℕ eX NB) (c : ℕ) (x : X) : (refNumP n c).run x = 3 * n.run x + c := by
  simp [refNumP, constant_run]; ring

variable (litP : Program (SIn P) (List CToken) (sinBits P) TB) (rokP condP : Program (SIn P) Bool (sinBits P) BB)

/-- A reference to the part `c` of the node of the field `k`. -/
abbrev krefP (k c : ℕ) : Program (SIn P) Seg (sinBits P) segBits := segInrP (refNumP (numP sxE k) c)

/-- Three templates. -/
abbrev tms3 (t0 t1 t2 : Program (SIn P) (Option (List Seg)) (sinBits P) TmB) :
    Program (SIn P) (List (Option (List Seg))) (sinBits P) (listBitEncoding TmB) :=
  econsP t0 (econsP t1 (singleProgram t2))

/-- A template of fixed segments. -/
abbrev segsP (l : List (Program (SIn P) Seg (sinBits P) segBits)) : Program (SIn P) (Option (List Seg)) (sinBits P) TmB :=
  someSegsP (l.foldr (fun g acc => econsP g acc) (constant _ _ []))

/-- **The three templates of the keys of a node**, as a program. -/
def keyTmsP : Program (SIn P) (List (Option (List Seg))) (sinBits P) (listBitEncoding TmB) :=
  let tag := enodeTagP (sxE (P := P))
  let lit := segsP [segInlP litP]
  let e0 := segsP []
  let rotT := someSegsP (econsP (segInlP litP) (ifProgram rokP (singleProgram (krefP 2 0)) (constant _ _ [])))
  ifProgram (isNatProgram tag 0) (tms3 lit lit lit) <|
  ifProgram (isNatProgram tag 8) (tms3 lit lit lit) <|
  ifProgram (isNatProgram tag 2) (tms3 (segsP [krefP 0 0, krefP 1 0]) (segsP [krefP 0 1, krefP 1 1]) e0) <|
  ifProgram (isNatProgram tag 11)
    (tms3 (segsP [krefP 0 0, krefP 1 0]) (segsP [krefP 0 1, krefP 1 1]) (segsP [krefP 0 2, krefP 1 2])) <|
  ifProgram (isNatProgram tag 3) (tms3 (segsP [krefP 1 0]) (segsP [krefP 1 0]) (segsP [krefP 1 2])) <|
  ifProgram (isNatProgram tag 4) (tms3 (segsP [krefP 0 0]) (segsP [krefP 0 0]) e0) <|
  ifProgram (isNatProgram tag 5) (tms3 (segsP [krefP 0 0]) (segsP [krefP 0 0]) e0) <|
  ifProgram (isNatProgram tag 13) (tms3 (segsP [krefP 0 0]) (segsP [krefP 0 0]) e0) <|
  ifProgram (isNatProgram tag 6) (tms3 (segsP [krefP 1 2, krefP 0 1]) (segsP [krefP 1 2, krefP 0 1]) e0) <|
  ifProgram (isNatProgram tag 12)
    (ifProgram condP (tms3 (segsP [krefP 0 0]) (segsP [krefP 0 0]) e0)
      (tms3 (segsP [krefP 0 2, krefP 1 1]) (segsP [krefP 0 2, krefP 1 1]) e0)) <|
  ifProgram (isNatProgram tag 7) (tms3 (segsP [krefP 1 0]) (segsP [krefP 1 1]) (segsP [krefP 1 2])) <|
  ifProgram (isNatProgram tag 10) (tms3 lit lit e0) <|
  ifProgram (isNatProgram tag 15) (tms3 rotT rotT e0) <|
  tms3 e0 e0 e0

theorem keyTmsP_run (x : SIn P) :
    (keyTmsP litP rokP condP).run x = keyTms (litP.run x) (rokP.run x) (condP.run x) x.1.1.2 := by
  obtain ⟨⟨⟨i, e⟩, tbl⟩, c⟩ := x
  cases e <;>
    simp [keyTmsP, ifProgram_run, enodeTagP, ENode.fields, keyTms, segsP, constant_run, kref] <;>
    split_ifs <;> simp

end Tms

/-! ## The references of the templates -/

theorem length_keyTms (lit : List CToken) (rok cond : Bool) (e : ENode) : (keyTms lit rok cond e).length = 3 := by
  cases e <;> simp only [keyTms] <;> (try split_ifs) <;> rfl

theorem lp0 (μ : ℕ → ℕ) (a : ℕ) : μ (3 * a) ≤ partsMax μ a := le_partsMax μ a 0 (by omega)
theorem lp1 (μ : ℕ → ℕ) (a : ℕ) : μ (3 * a + 1) ≤ partsMax μ a := le_partsMax μ a 1 (by omega)
theorem lp2 (μ : ℕ → ℕ) (a : ℕ) : μ (3 * a + 2) ≤ partsMax μ a := le_partsMax μ a 2 (by omega)

theorem segRefs_keyTms_sum (lit : List CToken) (rok cond : Bool) (e : ENode) (c : ℕ) (hc : c < 3) (μ : ℕ → ℕ) :
    ((segRefs ((keyTms lit rok cond e).getD c none)).map μ).sum ≤ (e.refs.map (partsMax μ)).sum := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
  cases e <;> (try cases cond) <;> (try cases rok) <;>
    simp [keyTms, segRefs, kref, ENode.refs] <;>
    first
      | omega
      | exact lp0 μ _
      | exact lp1 μ _
      | exact lp2 μ _
      | (gcongr <;> first | exact lp0 μ _ | exact lp1 μ _ | exact lp2 μ _)
      | exact le_trans (lp0 μ _) (by omega)

theorem segRefs_keyTms_lt (lit : List CToken) (rok cond : Bool) (e : ENode) (k : ℕ) (hb : ∀ a ∈ e.refs, a < k)
    (c : ℕ) (hc : c < 3) : ∀ q ∈ segRefs ((keyTms lit rok cond e).getD c none), q < 3 * k := by
  intro q hq
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
  cases e <;> (try cases cond) <;> (try cases rok) <;>
    simp [keyTms, segRefs, kref] at hq <;>
    simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb <;>
    omega

end SymPlGH.Paper.Section14Record
