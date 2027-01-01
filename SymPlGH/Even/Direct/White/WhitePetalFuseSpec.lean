module

public import SymPlGH.Even.Direct.White.WhitePetalFuseWrite
public import SymPlGH.Even.Direct.TreeRetire
public import SymPlGH.Even.Direct.FuseScale

/-!
# The fusion writer: value, well-formedness and the owner normal form

Section 14 and Lemma 14.34. For a plane disk `O` of nodes
the fusion takes, with internal ribbons `IO` and the boundary ports `Bd` in one piece, all of whose ribbons carry old
words based at the source one, the fusion writer multiplies the value by the scale of the fused node, a unit, keeps the
drawing well formed, leaves the other nodes and puts the owner of the fused node, in the owner normal form, on the
boundary ports in their order (`ReplayTable.FoldedExtraction.fuseWrite_spec`). The words the fusion reads at the ports
and the rows of the disk (`ReplayTable.FoldedExtraction.fuseWrite_reads`) and the nodes it takes in the written program
(`ReplayTable.FoldedExtraction.fuseWrite_nodes`) are stated on their own.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The names of the two ends of a list are a permutation of the list twice. -/
theorem map_fst_bothEnds_perm : ∀ IO : List ℕ, ((bothEnds IO).map Prod.fst).Perm (IO ++ IO)
  | [] => List.Perm.refl _
  | e :: IO => by
    have ih := map_fst_bothEnds_perm IO
    simp only [bothEnds,List.flatMap_cons,List.map_cons,List.cons_append,List.nil_append] at ih ⊢
    exact List.Perm.cons e ((List.Perm.cons e ih).trans List.perm_middle.symm)

/-- The names of the ports of a disk whose ports are the two ends of its internal ribbons and the boundary ports. -/
theorem portList_of_ports {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) : (portList O).Perm (IO ++ (IO ++ Bd.map Prod.fst)) := by
  have h1 : portList O = (O.flatMap Prod.snd).map Prod.fst := by
    simp [portList,List.map_flatMap]
  rw [h1]
  refine (ports.map Prod.fst).trans ?_
  rw [List.map_append,← List.append_assoc]
  exact (map_fst_bothEnds_perm IO).append_right _

/-- The word address of a name is an address of the program or the first one. -/
theorem Macro.address_le (m : Macro) (wf : m.WellFormed) (e : ℕ) : m.address e < m.1.length ∨ m.address e = 0 := by
  unfold Macro.address
  cases h : m.2.1.lookup e with
  | none => exact Or.inr rfl
  | some a =>
    left
    obtain ⟨l₁,l₂,hl,_⟩ := List.lookup_eq_some_iff.mp h
    exact wf.addresses (e,a) (by rw [hl]; simp)

/-- The crossing address beyond the crossings is zero. -/
alias crossSeqAddress_out := SymPlGH.Record.Direct.crossSeqAddress_of_ge

/-- **The coupons of the nodes of a disk** at the words of a program: a coupon node on the word of its row, or a coupon
of the recipe of an owner node. -/
def FuseNodeTriple (O : List MacroVertex) (ws : WordProgram) (word : ℕ → Word) (c : ℕ × ℕ × ℕ) : Prop :=
  (∃ v ∈ O, ∃ l, v.1 = .inl l ∧ c.1 = l ∧ ws.word c.2.1 = [] ∧ ws.word c.2.2 = v.2.flatMap (portWord word)) ∨
  (∃ v ∈ O, ∃ recipe, v.1 = .inr recipe ∧ c ∈ recipeTriples recipe)

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- The address of a key lies in the extended program. -/
theorem fuseKeyAddr_lt (ws : WordProgram) (vl rs : List ℕ) (rows : List (List (ℕ × Bool))) (k : FuseWordKey) :
    X.fuseKeyAddr ws vl rs rows k < (ws ++ X.fuseMore ws vl rs rows).length := by
  have len : (ws ++ X.fuseMore ws vl rs rows).length =
      ws.length + (vl.length + 1) + (crossNodesSeq id (ws.length + (vl.length + 1)) (X.fuseLists ws vl rs rows)).length := by
    simp only [fuseMore,List.length_append,length_fuseAtoms]; omega
  rw [len]
  unfold fuseKeyAddr
  by_cases hk : (fuseKeys ws.length vl rs rows.length).idxOf k < (X.fuseLists ws vl rs rows).length
  · exact (crossSeqAddress_lt id _ _ _ hk).2
  · rw [crossSeqAddress_out id _ _ _ (by omega)]
    omega

/-- The addresses of the fusion lie in the extended program. -/
theorem fuseAddrsOf_below (ws : WordProgram) (vl rs : List ℕ) (rows : List (List (ℕ × Bool))) :
    (X.fuseAddrsOf ws vl rs rows).Below (ws ++ X.fuseMore ws vl rs rows).length := by
  have hlen : ws.length + (vl.length + 1) ≤ (ws ++ X.fuseMore ws vl rs rows).length := by
    simp only [fuseMore,List.length_append,length_fuseAtoms]; omega
  refine ⟨by simp only [fuseAddrsOf]; omega,fun M b => ?_,fun x M => X.fuseKeyAddr_lt _ _ _ _ _,
    fun x M => X.fuseKeyAddr_lt _ _ _ _ _,fun L R => X.fuseKeyAddr_lt _ _ _ _ _⟩
  cases b with
  | true => exact X.fuseKeyAddr_lt _ _ _ _ _
  | false => exact lt_of_lt_of_le (atomAddr_lt _ _ _) hlen

/-- **A node the fusion takes reads its ribbons only through their words.** -/
theorem FuseNode.congr_word {ws : WordProgram} {word word' : ℕ → Word} {v : MacroVertex} (h : X.FuseNode ws word v)
    (same : ∀ q ∈ v.2, word' q.1 = word q.1) : X.FuseNode ws word' v := by
  have rowSame : v.2.flatMap (portWord word') = v.2.flatMap (portWord word) :=
    List.flatMap_congr fun q hq => by simp only [portWord,same q hq]
  rcases h with ⟨l,hl,hnt,hnf,nat⟩ | ⟨s,ω,r,rfl,hω,wr⟩ | ⟨vb,va,J₀,hr,hb,ha,tb,ta,cb,ca,hsrc,htgt,tJ,nat⟩
  · exact Or.inl ⟨l,hl,hnt,hnf,by rw [rowSame]; exact nat⟩
  · exact Or.inr (Or.inl ⟨s,ω,r,rfl,hω,by rw [same (r,false) List.mem_cons_self]; exact wr⟩)
  · exact Or.inr (Or.inr ⟨vb,va,J₀,hr,hb,ha,tb,ta,cb,ca,hsrc,by rw [rowSame]; exact htgt,tJ,nat⟩)

variable {m : Macro} {O : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)}

/-- The rows of the fusion start are the second components of the nodes. -/
theorem fuseStart_fst : (X.fuseStart m O IO Bd).map Prod.fst = O.map Prod.snd := by
  refine List.ext_getElem (by simp [fuseStart]) fun n h1 h2 => ?_
  simp [fuseStart]

section Scales

variable {F : FuseAddrs} {ws : WordProgram} {pa : ℕ × Bool → ℕ}

/-- Iterated rotation keeps the scale nonzero. -/
theorem scale_rotKNF : ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), x.2.scale ≠ 0 → (X.rotKNF F ws pa k x).2.scale ≠ 0
  | 0, _, h => h
  | _ + 1, ([],_), h => h
  | k + 1, (p :: row,pay), h => by
    rw [rotKNF]
    refine scale_rotKNF k _ ?_
    show pay.scale * (X.tauScale _ pay.fb * X.tauScale _ pay.fa)⁻¹ ≠ 0
    exact mul_ne_zero h (inv_ne_zero (mul_ne_zero (X.tauScale_ne_zero _ _) (X.tauScale_ne_zero _ _)))

/-- The tensor keeps the scale nonzero. -/
theorem scale_tensorPay {pay₁ pay₂ : NFPay K} (h₁ : pay₁.scale ≠ 0) (h₂ : pay₂.scale ≠ 0) :
    (X.tensorPay F ws pay₁ pay₂).scale ≠ 0 :=
  mul_ne_zero (mul_ne_zero h₁ h₂) (inv_ne_zero (X.vnormScale_ne_zero _))

/-- An elimination step keeps the scales nonzero. -/
theorem scale_elimStepNF {nodes : List (List (ℕ × Bool) × NFPay K)} (h : ∀ x ∈ nodes, x.2.scale ≠ 0) :
    ∀ x ∈ X.elimStepNF F ws pa nodes, x.2.scale ≠ 0 := by
  unfold elimStepNF
  cases hf : fuseSplit nodes with
  | some q =>
    obtain ⟨p,x,y,rest⟩ := q
    obtain ⟨perm,_,_⟩ := fuseSplit_spec hf
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact X.scale_tensorPay (X.scale_rotKNF _ _ (h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))))
        (X.scale_rotKNF _ _ (h x (perm.symm.subset List.mem_cons_self)))
    · exact h z (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  | none =>
    cases hc : capSplit nodes with
    | some q =>
      obtain ⟨p,x,rest⟩ := q
      obtain ⟨perm,_,_⟩ := capSplit_spec hc
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact X.scale_rotKNF _ _ (h x (perm.symm.subset List.mem_cons_self))
      · exact h z (perm.symm.subset (List.mem_cons_of_mem _ hz))
    | none => exact h

/-- The elimination keeps the scales nonzero. -/
theorem scale_eliminateNF : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NFPay K)), (∀ x ∈ nodes, x.2.scale ≠ 0) →
    ∀ x ∈ X.eliminateNF F ws pa k nodes, x.2.scale ≠ 0
  | 0, _, h => h
  | k + 1, _, h => scale_eliminateNF k _ (X.scale_elimStepNF h)

/-- Closing keeps the scale nonzero. -/
theorem scale_closeNF : ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, x.2.scale ≠ 0) →
    (X.closeNF F ws nodes).2.scale ≠ 0
  | [], _ => one_ne_zero
  | x :: xs, h => X.scale_tensorPay (h x List.mem_cons_self)
      (scale_closeNF xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The initial payload has scale one. -/
theorem scale_initPay (rowAddr : ℕ → ℕ) (i : ℕ) (v : MacroVertex) : (initPay T F pa rowAddr i v).scale = 1 :=
  SymPlGH.Record.Direct.ReplayTable.FoldedExtraction.initPay_scale ..

end Scales

variable (m O IO Bd)

/-- **The words the fusion reads** (for Lemma 14.13): for a disk `O` whose ribbons carry old words based at the
source one, the program of the written drawing fits the addresses of the fusion, the word at the address of a port of a
ribbon of the disk is the word of the port, one a vacuum may cross, and the word at the row address of a node of the
disk is the word of its row. -/
theorem fuseWrite_reads (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e)) :
    T.FuseFits X (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
        (X.fuseCross m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)) ∧
      PortsFit (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fuseCross m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O))
        (X.fusePA m O IO Bd) (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (IO ++ Bd.map Prod.fst) ∧
      ∀ (i : ℕ) (h : i < O.length), (m.1 ++ X.fuseMoreOf m O IO Bd).word (X.fuseRowAddr m O IO Bd i) =
        O[i].2.flatMap (portWord (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)))) := by
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have portName : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun v hv q hq => wf.ports v (inO v hv) q hq
  have ribLt : ∀ e ∈ m.2.1.map Prod.fst, m.address e < m.1.length := fun e he => m.address_lt wf e he
  have rib : ∀ r ∈ fuseRibs m IO Bd, r < m.1.length ∧ (∀ a ∈ m.1.word r, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (m.1.word r) := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact ⟨ribLt e (in_names e he),(oldBased e he).1,(oldBased e he).2⟩
  have rowsLt : ∀ row ∈ fuseRows m O, ∀ c ∈ row, c.1 < m.1.length + (X.vacLetters.length + 1) := by
    intro row hrow c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    have := ribLt q.1 (portName v hv q hq)
    simp only; omega
  have fits : T.FuseFits X (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd)
      (X.fuseCross m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)) := X.fuseFits_more rib rowsLt
  have wordSame : ∀ e ∈ m.2.1.map Prod.fst,
      macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) e = macroWord m e :=
    fun e he => macroWord_extendWords m wf _ e he
  have atomWord : ∀ e ∈ m.2.1.map Prod.fst, (m.1 ++ fuseAtoms X.vacLetters).word (m.address e) = macroWord m e :=
    fun e he => word_fuseAtoms_old _ _ (ribLt e he)
  have entry : ∀ e ∈ IO ++ Bd.map Prod.fst, ∀ bb : Bool,
      (m.address e,bb) ∈ fuseEntries m.1.length X.vacLetters (fuseRibs m IO Bd) := by
    intro e he bb
    simp only [fuseEntries,List.mem_append,List.mem_flatMap]
    left
    refine ⟨m.address e,List.mem_map_of_mem he,?_⟩
    cases bb <;> simp
  have pf : PortsFit (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fuseCross m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O))
      (X.fusePA m O IO Bd) (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (IO ++ Bd.map Prod.fst) := by
    refine ⟨fun e he bb => ?_,fun e he bb => List.mem_map_of_mem (entry e he bb)⟩
    show (m.1 ++ X.fuseMore m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)).word
      (X.fuseCrossAddr m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O) (m.address e,bb)) = _
    rw [X.word_fuseCrossAddr (fun r hr => (rib r hr).1) rowsLt (entry e he bb)]
    have hw := atomWord e (in_names e he)
    have hw' := wordSame e (in_names e he)
    cases bb
    · show (m.1 ++ fuseAtoms X.vacLetters).word (m.address e) = macroWord (m.extendWords _) e
      rw [hw,hw']
    · show WordNode.dualWord ((m.1 ++ fuseAtoms X.vacLetters).word (m.address e)) =
        WordNode.dualWord (macroWord (m.extendWords _) e)
      rw [hw,hw']
  have rowsOK : ∀ (i : ℕ) (h : i < O.length), (m.1 ++ X.fuseMoreOf m O IO Bd).word (X.fuseRowAddr m O IO Bd i) =
      O[i].2.flatMap (portWord (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)))) := by
    intro i hi
    have hk : FuseWordKey.row i ∈ fuseKeys m.1.length X.vacLetters (fuseRibs m IO Bd) (fuseRows m O).length := by
      simp only [fuseKeys,List.mem_append,List.mem_map,List.mem_range]
      exact Or.inr ⟨i,by simpa [fuseRows] using hi,rfl⟩
    show (m.1 ++ X.fuseMore m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)).word
      (X.fuseKeyAddr m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O) (.row i)) = _
    rw [X.word_fuseKeyAddr (X.fuseLists_lt (fun r hr => (rib r hr).1) rowsLt) hk]
    have e1 : (fuseRows m O).getD i [] = O[i].2.map fun q => (m.address q.1,q.2) := by
      simp [fuseRows,hi]
    simp only [fuseKeyList,e1,crossWord,List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    have hq' := portName O[i] (List.getElem_mem hi) q hq
    obtain ⟨e,bb⟩ := q
    cases bb
    · show (m.1 ++ fuseAtoms X.vacLetters).word (m.address e) = macroWord (m.extendWords _) e
      rw [atomWord e hq',wordSame e hq']
    · show WordNode.dualWord ((m.1 ++ fuseAtoms X.vacLetters).word (m.address e)) =
        WordNode.dualWord (macroWord (m.extendWords _) e)
      rw [atomWord e hq',wordSame e hq']
  exact ⟨fits, pf, rowsOK⟩

/-- **The nodes the fusion takes, in the written program** (for Lemma 14.13): the nodes of the disk
are nodes the fusion takes
in the program the fusion writes, and their ports lie on the internal and the boundary ribbons. -/
theorem fuseWrite_nodes (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) :
    (∀ v ∈ O, X.FuseNode (m.1 ++ X.fuseMoreOf m O IO Bd) (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) v) ∧
      ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst := by
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  refine ⟨fun v hv => FuseNode.congr_word X (FuseNode.append X (kinds v hv) (wf.recipes v (inO v hv)) _)
    fun q hq => macroWord_extendWords m wf _ q.1 (wf.ports v (inO v hv) q hq), fun v hv q hq => ?_⟩
  have h1 := ports.subset (List.mem_flatMap.mpr ⟨v,hv,hq⟩)
  rcases List.mem_append.mp h1 with h2 | h2
  · exact List.mem_append_left _ (mem_bothEnds.mp h2)
  · exact List.mem_append_right _ (List.mem_map_of_mem h2)

/-- **The fusion writer** (for Lemma 14.13): for a plane disk `O` of nodes the fusion takes, with
internal ribbons `IO` and the boundary ports `Bd` in one piece, all of whose ribbons carry old words based at the source
one, the value is the scale of the fused node, a unit, times the value of the written drawing; the written drawing is
well formed, keeps the other nodes and puts the owner of the fused node on the boundary ports, in their order; the owner
is in the owner normal form; the program is extended; the ribbons are those of the drawing but the internal ribbons of
the disk, with their words. -/
theorem fuseWrite_spec (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd) :
    macroDenote T.alphabet m = (X.fusedNode m O IO Bd).2.scale * macroDenote T.alphabet (X.fuseWrite m O IO Bd) ∧
      (X.fusedNode m O IO Bd).2.scale ≠ 0 ∧ (X.fuseWrite m O IO Bd).WellFormed ∧
      (X.fuseWrite m O IO Bd).2.2.Perm (Z ++ [X.fusedOwner m O IO Bd]) ∧ (X.fusedNode m O IO Bd).1 = Bd ∧
      T.OwnerNormalForm (X.fuseWrite m O IO Bd).1 (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) ∧
      RecipeTyped (X.fuseWrite m O IO Bd).1 (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2)
        (Bd.flatMap (portWord (macroWord (X.fuseWrite m O IO Bd)))) ∧
      TriplesIn (fun c => FuseNodeTriple O (X.fuseWrite m O IO Bd).1 (macroWord m) c ∨
        X.FuseAtom (X.fuseWrite m O IO Bd).1 c) (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2) ∧
      (X.fuseWrite m O IO Bd).1 = m.1 ++ X.fuseMoreOf m O IO Bd ∧
      (∀ e, e ∈ (X.fuseWrite m O IO Bd).2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ∉ IO) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∉ IO → macroWord (X.fuseWrite m O IO Bd) e = macroWord m e) ∧
      ∀ c : ℕ → List ℕ, (∀ q ∈ Bd, Valid T.alphabet.dim (macroWord m q.1) (c q.1)) →
        regionValue T.alphabet (X.fuseWrite m O IO Bd).1 (macroWord m) IO O c =
          (X.fusedNode m O IO Bd).2.scale * (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).eval
            T.alphabet (X.fuseWrite m O IO Bd).1 (Bd.flatMap (portColour c)) [] := by
  have wf₁ : (m.extendWords (X.fuseMoreOf m O IO Bd)).WellFormed := m.wellFormed_extendWords wf _
  have sub : O.Subperm m.2.2 := (List.sublist_append_left O Z).subperm.trans hn.symm.subperm
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have portName : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ m.2.1.map Prod.fst := fun v hv q hq => wf.ports v (inO v hv) q hq
  have wordSame : ∀ e ∈ m.2.1.map Prod.fst,
      macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) e = macroWord m e :=
    fun e he => macroWord_extendWords m wf _ e he
  obtain ⟨fits, pf, rowsOK⟩ := X.fuseWrite_reads m O IO Bd wf hn in_names oldBased
  obtain ⟨kinds', inEs⟩ := X.fuseWrite_nodes m O IO Bd wf hn kinds ports
  have hS : ∀ (i : ℕ) (h : i < O.length), (∀ l, O[i].1 = .inl l → FuseNodeTriple O (m.1 ++ X.fuseMoreOf m O IO Bd)
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (l,(X.fuseF m O IO Bd).e₀,X.fuseRowAddr m O IO Bd i)) ∧
      ∀ recipe, O[i].1 = .inr recipe → ∀ c ∈ recipeTriples recipe, FuseNodeTriple O (m.1 ++ X.fuseMoreOf m O IO Bd)
        (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) c := by
    intro i hi
    exact ⟨fun l hl => Or.inl ⟨O[i],List.getElem_mem hi,l,hl,rfl,fits.empty,rowsOK i hi⟩,
      fun recipe hr c hc => Or.inr ⟨O[i],List.getElem_mem hi,recipe,hr,hc⟩⟩
  have h0 := X.fuseNet_init fits pf kinds' rowsOK ports nd bd_out bdNd inEs hS
  have plane' : PlanarRows ((X.fuseStart m O IO Bd).map Prod.fst ++ [(Bd.map Direct.mate).reverse]) := by
    rw [X.fuseStart_fst]; exact plane
  have joined' : RowsJoined ((X.fuseStart m O IO Bd).map Prod.fst) Bd := by
    rw [X.fuseStart_fst]; exact joined
  obtain ⟨hE,planeE,joinedE⟩ := FuseNet.eliminateAll fits pf IO.length (X.fuseStart m O IO Bd) IO rfl h0 plane' joined'
  obtain ⟨rowPerm,V,hRep,hZV⟩ := FuseNet.close fits pf hE
  have closedRow : (X.fusedClosed m O IO Bd).1.rotate
      ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false))) = Bd := by
    have := FuseNet.finalRow hE planeE joinedE
    rwa [← FoldedExtraction.closeNF_fst (X := X) (F := X.fuseF m O IO Bd)
      (ws := m.1 ++ X.fuseMoreOf m O IO Bd)] at this
  have rowEq : (X.fusedNode m O IO Bd).1 = Bd := by
    rw [fusedNode,FoldedExtraction.rotKNF_fst]
    exact closedRow
  have closedEs : ∀ q ∈ (X.fusedClosed m O IO Bd).1, q.1 ∈ IO ++ Bd.map Prod.fst := fun q hq =>
    List.mem_append_right _ (List.mem_map_of_mem (rowPerm.subset hq))
  have hRep' := FoldedExtraction.NFRep.rotK fits pf ((X.fusedClosed m O IO Bd).1.idxOf (Bd.headD (0,false)))
    (X.fusedClosed m O IO Bd) closedEs hRep
  obtain ⟨G,hJ,hfb,hfa,hV,hTr⟩ := hRep'
  -- the addresses of the recipes
  have hF := X.fuseAddrsOf_below m.1 X.vacLetters (fuseRibs m IO Bd) (fuseRows m O)
  have hpa : ∀ q, X.fusePA m O IO Bd q < (m.1 ++ X.fuseMoreOf m O IO Bd).length := by
    intro q
    obtain ⟨e,bb⟩ := q
    cases bb with
    | true => exact X.fuseKeyAddr_lt _ _ _ _ _
    | false =>
      show m.address e < _
      have hlen : m.1.length + 1 ≤ (m.1 ++ X.fuseMoreOf m O IO Bd).length := by
        simp only [fuseMoreOf,fuseMore,List.length_append,length_fuseAtoms]; omega
      rcases m.address_le wf e with h | h <;> omega
  have hrowLt : ∀ i, X.fuseRowAddr m O IO Bd i < (m.1 ++ X.fuseMoreOf m O IO Bd).length :=
    fun i => X.fuseKeyAddr_lt _ _ _ _ _
  have startWithin : ∀ x ∈ X.fuseStart m O IO Bd, x.2.map.Within (m.1 ++ X.fuseMoreOf m O IO Bd).length := by
    intro x hx
    obtain ⟨n,hn',rfl⟩ := List.mem_mapIdx.mp hx
    refine within_initPay hF hpa hrowLt n O[n] fun recipe hr => ?_
    exact (wf.recipes _ (inO _ (List.getElem_mem hn')) recipe hr).mono (by simp)
  have ownerWithin : (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).Within
      (m.1 ++ X.fuseMoreOf m O IO Bd).length :=
    X.within_ownerRecipe hF (X.within_rotKNF hF hpa _ _
      (X.within_closeNF hF _ (X.within_eliminateNF hF hpa _ _ startWithin)))
  have scaleNe : (X.fusedNode m O IO Bd).2.scale ≠ 0 := by
    refine X.scale_rotKNF _ _ (X.scale_closeNF _ (X.scale_eliminateNF _ _ fun x hx => ?_))
    obtain ⟨n,_,rfl⟩ := List.mem_mapIdx.mp hx
    rw [scale_initPay]
    exact one_ne_zero
  -- the internal ribbons are read by the disk only
  have count2 : ∀ e ∈ IO, (portList O).count e = 2 := by
    intro e he
    have hb : e ∉ Bd.map Prod.fst := by
      intro h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact bd_out q hq he
    rw [(portList_of_ports ports).count_eq]
    simp [List.count_append,List.count_eq_one_of_mem nd he,List.count_eq_zero_of_not_mem hb]
  have restPorts : ∀ v ∈ eraseAll (m.extendWords (X.fuseMoreOf m O IO Bd)).2.2 O, ∀ p ∈ v.2,
      p.1 ∈ (m.extendWords (X.fuseMoreOf m O IO Bd)).2.1.map Prod.fst ∧ p.1 ∉ IO := by
    intro v hv p hp
    have hv' : v ∈ m.2.2 := (eraseAll_append_perm m.2.2 O sub).subset (List.mem_append_left _ hv)
    refine ⟨wf.ports v hv' p hp,fun hI => ?_⟩
    exact eraseAll_away _ wf₁ O sub p.1 (count2 p.1 hI) v hv (List.mem_map_of_mem hp)
  have local_ : ∀ c : ℕ → List ℕ, (∀ e ∈ ((m.extendWords (X.fuseMoreOf m O IO Bd)).2.1.map Prod.fst).filter
      (fun e => decide (e ∉ IO)), Valid T.alphabet.dim (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) e) (c e)) →
      regionValue T.alphabet (m.extendWords (X.fuseMoreOf m O IO Bd)).1
          (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) IO O c =
        (X.fusedNode m O IO Bd).2.scale * regionValue T.alphabet (X.fuseWrite m O IO Bd).1
          (macroWord (X.fuseWrite m O IO Bd)) (([] : List (ℕ × ℕ)).map Prod.fst) [X.fusedOwner m O IO Bd] c := by
    intro c vc
    have vrow : ∀ p ∈ (X.fusedNode m O IO Bd).1, Valid T.alphabet.dim
        (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) p.1) (c p.1) := by
      intro p hp
      rw [rowEq] at hp
      refine vc _ (List.mem_filter.mpr ⟨in_names _ (List.mem_append_right _ (List.mem_map_of_mem hp)),?_⟩)
      simpa using bd_out p hp
    have vy := valid_rowColours pf _ (fun q hq => by
      rw [rowEq] at hq; exact List.mem_append_right _ (List.mem_map_of_mem hq)) vrow
    show regionValue T.alphabet (m.1 ++ X.fuseMoreOf m O IO Bd) (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)))
      IO O c = _
    rw [hZV c,hV c vrow]
    congr 1
    show _ = (([X.fusedOwner m O IO Bd].map (vertexTensor T.alphabet (X.fuseWrite m O IO Bd).1
      (macroWord (X.fuseWrite m O IO Bd)) c)).prod)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    show _ = (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).eval T.alphabet
      (m.1 ++ X.fuseMoreOf m O IO Bd) ((X.fusedNode m O IO Bd).1.flatMap (portColour c)) []
    exact (X.eval_ownerRecipe fits hfb hfa hJ _ vy).symm
  have region : ∀ c : ℕ → List ℕ, (∀ q ∈ Bd, Valid T.alphabet.dim (macroWord m q.1) (c q.1)) →
      regionValue T.alphabet (X.fuseWrite m O IO Bd).1 (macroWord m) IO O c =
        (X.fusedNode m O IO Bd).2.scale * (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).eval
          T.alphabet (X.fuseWrite m O IO Bd).1 (Bd.flatMap (portColour c)) [] := by
    intro c vB
    have vrow : ∀ p ∈ (X.fusedNode m O IO Bd).1, Valid T.alphabet.dim
        (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)) p.1) (c p.1) := by
      intro p hp
      rw [rowEq] at hp
      rw [wordSame p.1 (in_names _ (List.mem_append_right _ (List.mem_map_of_mem hp)))]
      exact vB p hp
    have vy := valid_rowColours pf _ (fun q hq => by
      rw [rowEq] at hq; exact List.mem_append_right _ (List.mem_map_of_mem hq)) vrow
    have e1 : regionValue T.alphabet (X.fuseWrite m O IO Bd).1 (macroWord m) IO O c =
        regionValue T.alphabet (m.1 ++ X.fuseMoreOf m O IO Bd) (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)))
          IO O c := by
      refine regionValue_congr_word T.alphabet _ _ _ IO O (fun e he => ?_) c
      rcases he with he | he
      · exact (wordSame e (in_names e (List.mem_append_left _ he))).symm
      · obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp he
        obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
        exact (wordSame q.1 (portName v hv q hq')).symm
    rw [e1,hZV c,hV c vrow]
    congr 1
    have hB : (X.fusedNode m O IO Bd).1.flatMap (portColour c) = Bd.flatMap (portColour c) := by rw [rowEq]
    rw [← hB]
    exact (X.eval_ownerRecipe fits hfb hfa hJ _ vy).symm
  have val := macroDenote_replaceRegion T.alphabet (m.extendWords (X.fuseMoreOf m O IO Bd)) O
    [X.fusedOwner m O IO Bd] IO [] (X.fusedNode m O IO Bd).2.scale sub wf₁.names
    (fun e he => in_names e (List.mem_append_left _ he)) nd (by simp) (by simp) restPorts
    (fun v hv recipe hr => wf₁.recipes v ((eraseAll_append_perm m.2.2 O sub).subset (List.mem_append_left _ hv))
      recipe hr) local_
  rw [macroDenote_extendWords _ _ wf] at val
  have bdWords : ∀ q ∈ Bd, macroWord (X.fuseWrite m O IO Bd) q.1 = macroWord m q.1 := by
    intro q hq
    have hn' := in_names q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))
    show macroWord ((m.extendWords (X.fuseMoreOf m O IO Bd)).replaceRegion O [X.fusedOwner m O IO Bd] IO []) q.1 = _
    rw [macroWord_replaceRegion _ _ _ _ _ q.1 (bd_out q hq) (by simp)]
    exact wordSame q.1 hn'
  refine ⟨val,scaleNe,?_,?_,rowEq,?_,?_,?_,rfl,fun e => ?_,fun e he hI => ?_,region⟩
  · refine (m.extendWords (X.fuseMoreOf m O IO Bd)).wellFormed_replaceRegion_ports wf₁ O [X.fusedOwner m O IO Bd]
      IO [] sub (Bd.map Prod.fst) (portList_of_ports ports) ?_ nd (by simp) (fun x hx h => ?_)
      (by simp) (by simp) (by simp) ?_
    · simp [portList,fusedOwner,rowEq]
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact bd_out q hq hx
    · intro v hv recipe hr
      rw [List.mem_singleton] at hv
      subst hv
      simp only [fusedOwner,Sum.inr.injEq] at hr
      subst hr
      exact ownerWithin
  · show (eraseAll m.2.2 O ++ [X.fusedOwner m O IO Bd]).Perm (Z ++ [X.fusedOwner m O IO Bd])
    refine List.Perm.append_right _ ?_
    have := eraseAll_perm O hn
    rwa [eraseAll_append_left] at this
  · exact X.ownerNormalForm_ownerRecipe fits hfb hfa hJ
  · have D := Expr.den_comp (Expr.den_tensor (X.den_vexprE fits hfb) (X.den_vexprE fits hfa)) hJ.1
    have hsrc : (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).src
        (m.1 ++ X.fuseMoreOf m O IO Bd) = [] := D.1
    have htgt : (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).tgt (m.1 ++ X.fuseMoreOf m O IO Bd) =
        ((X.fusedNode m O IO Bd).1.map (X.fusePA m O IO Bd)).flatMap (m.1 ++ X.fuseMoreOf m O IO Bd).word := D.2.1
    have htyped : (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).Typed
        (m.1 ++ X.fuseMoreOf m O IO Bd) := D.2.2.2
    refine ⟨htyped,hsrc,?_⟩
    show (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2).tgt (m.1 ++ X.fuseMoreOf m O IO Bd) = _
    rw [htgt,rowEq,rowWord_fit pf Bd fun q hq => List.mem_append_right _ (List.mem_map_of_mem hq)]
    refine List.flatMap_congr fun q hq => ?_
    have hn' := in_names q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))
    simp only [portWord,bdWords q hq,wordSame q.1 hn']
  · refine triplesIn_comp.mpr ⟨triplesIn_tensor.mpr ⟨(X.triplesIn_vexprE fits hfb).mono fun _ h => Or.inr h,
      (X.triplesIn_vexprE fits hfa).mono fun _ h => Or.inr h⟩,hTr.mono fun c h => ?_⟩
    rcases h with (⟨v,hv,l,hl,e1,e2,e3⟩ | h) | h
    · refine Or.inl (Or.inl ⟨v,hv,l,hl,e1,e2,e3.trans (List.flatMap_congr fun q hq => ?_)⟩)
      simp only [portWord,wordSame q.1 (portName v hv q hq)]
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · show e ∈ ((m.2.1.filter fun r : ℕ × ℕ => decide (r.1 ∉ IO)) ++ []).map Prod.fst ↔ _
    simp [List.mem_filter]
  · show macroWord ((m.extendWords (X.fuseMoreOf m O IO Bd)).replaceRegion O [X.fusedOwner m O IO Bd] IO []) e = _
    rw [macroWord_replaceRegion _ _ _ _ _ e hI (by simp)]
    exact wordSame e he

/-- One boundary port lies in one piece. -/
theorem rowsJoined_single {rows : List (List (ℕ × Bool))} {b : ℕ × Bool} (hb : ∃ x ∈ rows, b ∈ x) :
    RowsJoined rows [b] := by
  obtain ⟨x,hx,hbx⟩ := hb
  exact rowsJoined_of_row hx fun q hq => by rw [List.mem_singleton.mp hq]; exact hbx

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
