module

public import SymPlGH.Paper.Section14PlusDetachedReaderPos
public import SymPlGH.Paper.Section14PlusDetachedLetterEs
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintGoodReaders
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSplice
public import SymPlGH.Paper.Section14PlusDiscNamesCorr

/-!
# The readers of the tree of a detached tree at the disc of the tree (Section 14.10, Lemma 14.47)

In the expansion of a subtree of a detached tree (`PlusCatalogue.treeMap`) the readers lie on the legs of its local
tensors: the listed readouts and the equality tensors of three legs; the crossings of the branch carry none. The letters
of those local tensors go to the same letters of their copies inside the local tensors of the disc of the subtree
(`detTreeImg`): the readout inside `readCapPiece`, the equality tensor inside `dupCupPiece`. The variables of the disc
of the subtree come in the order of those of the expansion, so a reader goes to a reader of a copy whose variable
has, in the written-out disc, the place of the variable of the reader in the expansion (`detTree_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem nVars_of_noVars : ∀ c : CExpr S, cexprNoVars c = true → nVars c = 0
  | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => rfl
  | .comp f g, h | .tensor f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      have h1 := nVars_of_noVars f h.1
      have h2 := nVars_of_noVars g h.2
      simp only [nVars, CExpr.varKinds, List.length_append] at *
      omega
  | .occ _, h | .read _, h | .select _, h => by simp [cexprNoVars] at h

/-- A reader of an expression at another first leaf and first variable. -/
theorem varLetters_shift_mem {c : CExpr S} {vb o : ℕ} {x : ℕ × ℕ} {v : ℕ} (h : (x, v) ∈ varLetters c vb o)
    (vb' o' : ℕ) : ((o' + (x.1 - o), x.2), vb' + (v - vb)) ∈ varLetters c vb' o' := by
  rw [varLetters_shift c vb vb' o o']
  refine List.mem_map.mpr ⟨(x, v), h, ?_⟩
  simp only [Prod.mk.injEq, and_true]
  omega

variable (ws : WordProgram)

/-- **The letter of a reader is a letter of its leaf.** -/
theorem varLetters_leaf_lt : ∀ (c : CExpr S) (vb o : ℕ) (x : ℕ × ℕ) (v : ℕ), (x, v) ∈ varLetters c vb o →
    ∃ e ∈ leavesFrom c o, x.2 < (runSrc ws e.2 0).length + (runTgt ws e.2 0).length
  | .comp f g, vb, o, x, v, h | .tensor f g, vb, o, x, v, h => by
      simp only [varLetters, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨e, he, hl⟩ := varLetters_leaf_lt f _ _ x v h
        exact ⟨e, by simp [leavesFrom, he], hl⟩
      · obtain ⟨e, he, hl⟩ := varLetters_leaf_lt g _ _ x v h
        exact ⟨e, by simp [leavesFrom, he], hl⟩
  | .read a, vb, o, x, v, h => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨(o, .read a), by simp [leavesFrom], by simp [runSrc, runTgt, lettersAt]⟩
  | .select ls, vb, o, x, v, h => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
      obtain ⟨j, hj, rfl, -⟩ := h
      exact ⟨(o, .select ls), by simp [leavesFrom], by simp [runSrc, runTgt, lettersAt]; omega⟩
  | .occ _, _, _, _, _, h | .table _ _ _, _, _, _, _, h | .identity _, _, _, _, _, h | .cup _, _, _, _, _, h
  | .cap _, _, _, _, _, h => by simp [varLetters] at h

end Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The letter of a reader is below `letterBound`.** -/
theorem varLetters_lt_letterBound {c : CExpr P.R.signature} {vb o : ℕ} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ varLetters c vb o) : x.2 < letterBound ws c := by
  obtain ⟨e, he, hl⟩ := varLetters_leaf_lt ws c vb o x v h
  rw [leavesFrom_offset c o] at he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  unfold letterBound
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun e : ℕ × CExpr P.R.signature => (runSrc ws e.2 0).length + (runTgt ws e.2 0).length) he0)
  simp only at hl this
  omega

section Pieces

local notation "𝐊" => plusKinds Cat ws
local notation "𝐯" => pieceVars (P := P)

theorem nVars_idPorts (ps : List (ℕ × Bool)) : nVars (Cat.idPorts ws ps) = 0 :=
  nVars_of_noVars _ (cexprNoVars_idPorts Cat ws ps)

theorem nVars_crossRight (s c : Bool) (ps : List (ℕ × Bool)) : nVars (Cat.crossRight ws s c ps) = 0 :=
  nVars_of_noVars _ (cexprNoVars_crossRight Cat ws s c ps)

theorem nVars_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : nVars (Cat.crossLeft ws s c ps) = 0 :=
  nVars_of_noVars _ (cexprNoVars_crossLeft Cat ws s c ps)

theorem wsum_chiTerm (s : Bool) (ps : List (ℕ × Bool)) : Term.wsum 𝐯 (chiTerm Cat ws s ps) = 0 := by
  simp [chiTerm, Term.wsum, pieceVars, crossPiece, crossDualPiece, crossDualExpr, nVars_crossRight,
    nVars_crossLeft, nVars_idPorts, nVars, CExpr.varKinds]

/-- **The wraps by the blocks of a string** have the disc inside at `p36WrapSteps`, with no variable before it. -/
theorem crossWraps_sub (s : Bool) (D : Disc Letter (Piece P)) :
    ∀ rs : List (ℕ × Bool), ((crossWraps Cat ws s rs D).term 𝐊).sub (p36WrapSteps rs.length) = some (D.term 𝐊)
  | [] => by simp [crossWraps, p36WrapSteps, Term.sub]
  | r :: rs => by
      have := crossWraps_sub s D rs
      rw [show crossWraps Cat ws s (r :: rs) D = crossWrap Cat ws s _ (crossWraps Cat ws s rs D) from rfl]
      simpa [crossWrap, Disc.term, p36WrapSteps, Term.sub] using this

theorem crossWraps_wpre (s : Bool) (D : Disc Letter (Piece P)) (q : List Step) :
    ∀ rs : List (ℕ × Bool), Term.wpre 𝐯 ((crossWraps Cat ws s rs D).term 𝐊) (p36WrapSteps rs.length ++ q) =
      Term.wpre 𝐯 (D.term 𝐊) q
  | [] => by simp [crossWraps, p36WrapSteps]
  | r :: rs => by
      have := crossWraps_wpre s D q rs
      rw [show crossWraps Cat ws s (r :: rs) D = crossWrap Cat ws s _ (crossWraps Cat ws s rs D) from rfl]
      simp only [crossWrap, Disc.term, p36WrapSteps, List.length_cons, List.cons_append, List.nil_append,
        Term.wpre, Term.wsum, pieceVars_cup, wsum_chiTerm, this]
      simp

theorem crossWraps_wsum (s : Bool) (D : Disc Letter (Piece P)) :
    ∀ rs : List (ℕ × Bool), Term.wsum 𝐯 ((crossWraps Cat ws s rs D).term 𝐊) = Term.wsum 𝐯 (D.term 𝐊)
  | [] => by simp [crossWraps]
  | r :: rs => by
      have := crossWraps_wsum s D rs
      rw [show crossWraps Cat ws s (r :: rs) D = crossWrap Cat ws s _ (crossWraps Cat ws s rs D) from rfl]
      simp only [crossWrap, Disc.term, Term.wsum, pieceVars_cup, wsum_chiTerm, this]
      simp

end Pieces

section Tree

variable (lg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)
  (hleaf : ∀ j o a, leafCount (lg i j o a) = 1)

local notation "𝐊" => plusKinds Cat ws
local notation "𝐯" => pieceVars (P := P)

/-- **A reader read at the disc**: the letter of the disc of a reader (letter number `x.2`) is a letter of a local tensor
`a` of the disc `D` (at the path `p` under `pre`, the offset `dl` of leaves), which carries the reader at that letter
with the variable `mA` of `a`, and the variable there in the written-out disc is the variable `r` of the disc. -/
def ImgReader (D : Disc Letter (Piece P)) (img : Option DImg) (pre : List Step) (x : ℕ × ℕ) (r : ℕ) : Prop :=
  ∃ p dl a mA, img = some (pre ++ p, dl, x.2) ∧ (D.term 𝐊).sub p = some (.atom a) ∧
    (∀ vb' o', ((o' + dl, x.2), vb' + mA) ∈ varLetters a.expr vb' o') ∧ Term.wpre 𝐯 (D.term 𝐊) p + mA = r

theorem leafCount_crossRight_one (c : Bool) (q : ℕ × Bool) : leafCount (Cat.crossRight ws s c [q]) = 12 := by
  simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.crossProgram,
    PlusCatalogue.idPorts, leafCount]

/-- The readers of a crossing node are those of its subtree, at the leaf `16` after its first. -/
theorem varLetters_crossNodeC_sub (Y Yd : ℕ × Bool) (c : CExpr P.R.signature) {vb o : ℕ} {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ varLetters (Cat.crossNodeC ws s Y Yd c) vb o) : (x, v) ∈ varLetters c vb (o + 16) := by
  have h' := varLetters_crossNodeC Cat ws s Y Yd c vb o x v h
  simpa [leafCount, nVars, CExpr.varKinds, nVars_crossRight, leafCount_crossRight_one] using h'

theorem nVars_crossNodeC_eq (Y Yd : ℕ × Bool) (c : CExpr P.R.signature) :
    nVars (Cat.crossNodeC ws s Y Yd c) = nVars c := by
  have := nVars_crossRight Cat ws s false [Y]
  simp only [PlusCatalogue.crossNodeC, nVars, CExpr.varKinds, List.length_append, List.length_nil] at this ⊢
  omega

theorem detCrossImg_inner {Y : ℕ × Bool} {rs : List (ℕ × Bool)} {pre : List Step} {o nc : ℕ}
    {inner : ℕ × ℕ → Option DImg} {x : ℕ × ℕ} (h1 : o + 16 ≤ x.1) (h2 : x.1 < o + 16 + nc) :
    detCrossImg Cat ws s Y rs pre o nc inner x = inner x := by
  unfold detCrossImg
  split_ifs <;> first | rfl | (exfalso; omega)

include hleaf in
theorem leafCount_readsAt (j : ℕ) : ∀ (off : ℕ) (w : Word), leafCount (Cat.readsAt ws (lg i j) off w) = w.length + 1
  | _, [] => rfl
  | off, a :: rest => by
      simp only [PlusCatalogue.readsAt, leafCount, hleaf, leafCount_readsAt j (off + 1) rest, List.length_cons]
      omega

/-- **The readers of a listed readout with its absorbed crossings at the disc of the readout.** -/
theorem detRead_readers (k : ℕ) : ∀ (d p j : ℕ) (G : List ℕ) (e : CExpr P.R.signature) (D : Disc Letter (Piece P)),
    Cat.readoutMap ws lg i s k d p j = some e → detRead Cat ws lg i s k d p j G = some D →
    nVars (flatten Cat ws (D.term 𝐊)) = nVars e ∧
      ∀ o pre vb x v, (x, v) ∈ varLetters e vb o →
        ImgReader Cat ws D (detReadImg Cat ws lg i s k d p j o G pre x) pre x (v - vb)
  | 0, p, j, G, e, D, he, hD => by
      have he' := he
      simp only [PlusCatalogue.readoutMap] at he'
      simp only [detRead, he', Option.map_some, Option.some.injEq] at hD
      subst hD
      refine ⟨?_, fun o pre vb x v hx => ?_⟩
      · rw [nVars_flatten]
        simp [readDisc0, readCapPiece, readPiece, Disc.term, Body.term, Term.wsum, pieceVars, nVars,
          CExpr.varKinds, nVars_crossLeft, nVars_idPorts]
      · obtain ⟨h1, h2, -⟩ := varLetters_bounds_gen e vb o x v hx
        refine ⟨[Step.compL], 1 + (x.1 - o), readCapPiece Cat ws s k p e, v - vb, ?_, ?_, ?_, ?_⟩
        · simp only [detReadImg, he, ite_eq_left (And.intro h1 h2)]
        · simp [readDisc0, Disc.term, Term.sub]
        · intro vb' o'
          have := varLetters_shift_mem hx vb' (o' + 1)
          simp only [readCapPiece, readPiece, varLetters, List.mem_append, leafCount]
          left; right; left; left
          simpa [Nat.add_assoc, Nat.add_comm 1, nVars, CExpr.varKinds] using this
        · simp [readDisc0, Disc.term, Term.wpre]
  | d + 1, p, j, G, e, D, he, hD => by
      cases hsp : readoutSplit ws p with
      | none => simp [PlusCatalogue.readoutMap, hsp] at he
      | some xz =>
          obtain ⟨xa, z⟩ := xz
          rw [readoutMap_succ Cat ws lg i s k d p j hsp] at he
          obtain ⟨inner, hinner, rfl⟩ := Option.map_eq_some_iff.mp he
          simp only [detRead, hsp, Option.bind_some, Option.map_eq_some_iff] at hD
          obtain ⟨Di, hDi, rfl⟩ := hD
          obtain ⟨hn, hr⟩ := detRead_readers k d z j _ inner Di hinner hDi
          refine ⟨?_, fun o pre vb x v hx => ?_⟩
          · rw [nVars_flatten, crossWraps_wsum, ← nVars_flatten, hn, nVars_crossNodeC_eq]
          · have hx' := varLetters_crossNodeC_sub Cat ws s _ _ inner hx
            obtain ⟨h1, h2, -⟩ := varLetters_bounds_gen inner vb (o + 16) x v hx'
            obtain ⟨q, dl, a, mA, hq, hs, hv, hw⟩ := hr (o + 16) (pre ++ p36WrapSteps (refsCut Cat ws (xa + 1) xa true
              (wrapCuts (oflat Cat ws xa true).length (oflat Cat ws z true).length G)).length) vb x v hx'
            refine ⟨p36WrapSteps (refsCut Cat ws (xa + 1) xa true
              (wrapCuts (oflat Cat ws xa true).length (oflat Cat ws z true).length G)).length ++ q, dl, a, mA, ?_, ?_,
              hv, ?_⟩
            · simp only [detReadImg, hsp, hinner, Option.map_some, Option.getD_some]
              rw [detCrossImg_inner Cat ws s (by omega) (by omega)]
              simpa using hq
            · rw [Term.sub_append _ _ _ _ (crossWraps_sub Cat ws s Di _)]; exact hs
            · rw [crossWraps_wpre]; exact hw

include hleaf in
theorem leafCount_wrapOcc_dup (j : ℕ) (kd : Fin P.R.signature.coupons) :
    leafCount (Cat.wrapOcc ws (lg i j) kd [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false]) = 6 := by
  simp only [PlusCatalogue.wrapOcc, leafCount, leafCount_readsAt Cat ws lg i hleaf]
  rfl

include hleaf in
mutual
/-- **The readers of the expansion of a subtree at the disc of the subtree**: the counters and the numbers of
variables of the two agree, and every reader goes to a reader of a copy of its local tensor in the disc with the same
place among the variables. -/
theorem detTree_readers : ∀ (t : RTree) (j : ℕ) (G : List ℕ) (tm : CExpr P.R.signature) (jt : ℕ)
    (D : Disc Letter (Piece P)) (jd : ℕ), Cat.treeMap ws lg i s t j = some (tm, jt) →
    detTree Cat ws lg i s t j G = some (D, jd) →
    jd = jt ∧ nVars (flatten Cat ws (D.term 𝐊)) = nVars tm ∧
      ∀ o pre vb x v, (x, v) ∈ varLetters tm vb o →
        ImgReader Cat ws D (detTreeImg Cat ws lg i s t j o G pre x) pre x (v - vb)
  | .equality cs, j, G, tm, jt, D, jd, hT, hD => by
      rw [PlusCatalogue.treeMap] at hT
      rw [detTree] at hD
      obtain ⟨h1, h2, h3⟩ := detForest_readers cs j G tm jt D jd hT hD
      exact ⟨h1, h2, fun o pre vb x v hx => by rw [detTreeImg]; exact h3 o pre vb x v hx⟩
  | .crossing key p inv c, j, G, tm, jt, D, jd, hT, hD => by
      rw [treeMap_crossing] at hT
      obtain ⟨⟨cm, cjt⟩, hcj, he⟩ := Option.map_eq_some_iff.mp hT
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨⟨dc, dcj⟩, hdc, he⟩ := hD
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hj, hn, hr⟩ := detTree_readers c j _ cm cjt dc dcj hcj hdc
      refine ⟨hj, ?_, fun o pre vb x v hx => ?_⟩
      · rw [nVars_flatten, crossWraps_wsum, ← nVars_flatten, hn, nVars_crossNodeC_eq]
      · have hx' := varLetters_crossNodeC_sub Cat ws s _ _ cm hx
        obtain ⟨h1, h2, -⟩ := varLetters_bounds_gen cm vb (o + 16) x v hx'
        obtain ⟨q, dl, a, mA, hq, hs, hv, hw⟩ := hr (o + 16) (pre ++ p36WrapSteps (refsCut Cat ws (p + 1) p (!inv)
          (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)).length) vb x v hx'
        refine ⟨p36WrapSteps (refsCut Cat ws (p + 1) p (!inv)
          (wrapCuts (oflat Cat ws p (!inv)).length (dualItemsLen Cat ws c.items) G)).length ++ q, dl, a, mA, ?_, ?_,
          hv, ?_⟩
        · simp only [detTreeImg, hcj, Option.map_some, Option.getD_some]
          rw [detCrossImg_inner Cat ws s (by omega) (by omega)]
          simpa using hq
        · rw [Term.sub_append _ _ _ _ (crossWraps_sub Cat ws s dc _)]; exact hs
        · rw [crossWraps_wpre]; exact hw
  | .readout key k p d, j, G, tm, jt, D, jd, hT, hD => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at hT
      obtain ⟨e, he0, he⟩ := hT
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨Dd, hDd, he⟩ := hD
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hn, hr⟩ := detRead_readers Cat ws lg i s k d p j G e Dd he0 hDd
      exact ⟨rfl, hn, fun o pre vb x v hx => by rw [detTreeImg]; exact hr o pre vb x v hx⟩
  | .corner _, j, G, tm, jt, D, jd, hT, hD => by
      rw [PlusCatalogue.treeMap] at hT
      cases hT

/-- **The readers of the expansion of the further subtrees at an equality tensor at their disc.** -/
theorem detForest_readers : ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (tm : CExpr P.R.signature) (jt : ℕ)
    (D : Disc Letter (Piece P)) (jd : ℕ), Cat.forestMap ws lg i s cs j = some (tm, jt) →
    detForest Cat ws lg i s cs j G = some (D, jd) →
    jd = jt ∧ nVars (flatten Cat ws (D.term 𝐊)) = nVars tm ∧
      ∀ o pre vb x v, (x, v) ∈ varLetters tm vb o →
        ImgReader Cat ws D (detForestImg Cat ws lg i s cs j o G pre x) pre x (v - vb)
  | .nil, j, G, tm, jt, D, jd, hT, hD => by
      rw [PlusCatalogue.forestMap] at hT
      cases hT
  | .cons t .nil, j, G, tm, jt, D, jd, hT, hD => by
      rw [PlusCatalogue.forestMap] at hT
      rw [detForest] at hD
      obtain ⟨h1, h2, h3⟩ := detTree_readers t j G tm jt D jd hT hD
      exact ⟨h1, h2, fun o pre vb x v hx => by rw [detForestImg]; exact h3 o pre vb x v hx⟩
  | .cons t (.cons t' rest), j, G, tm, jt, D, jd, hT, hD => by
      simp only [PlusCatalogue.forestMap] at hT
      obtain ⟨dup, hdup, hT⟩ := Option.bind_eq_some_iff.mp hT
      obtain ⟨⟨tmt, jtt⟩, htj, hT⟩ := Option.bind_eq_some_iff.mp hT
      obtain ⟨⟨tmr, jtr⟩, hrj, hT⟩ := Option.map_eq_some_iff.mp hT
      simp only [Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl⟩ := hT
      simp only [detForest, hdup, Option.bind_some] at hD
      obtain ⟨⟨Dt, jdt⟩, hDt, hD⟩ := Option.bind_eq_some_iff.mp hD
      obtain ⟨⟨Dr, jdr⟩, hDr, hD⟩ := Option.map_eq_some_iff.mp hD
      simp only [Prod.mk.injEq] at hD
      obtain ⟨rfl, rfl⟩ := hD
      obtain ⟨hjt, hnt, hrt⟩ := detTree_readers t (j + 1) _ tmt jtt Dt jdt htj hDt
      subst hjt
      obtain ⟨hjr, hnr, hrr⟩ := detForest_readers (.cons t' rest) jdt G tmr jtr Dr jdr hrj hDr
      unfold PlusCatalogue.occAt at hdup
      obtain ⟨kd, -, rfl⟩ := Option.map_eq_some_iff.mp hdup
      have hlc := leafCount_wrapOcc_dup Cat ws lg i s hleaf j kd
      have e1 : Term.wsum 𝐯 (Dr.term 𝐊) = nVars tmr := by rw [← nVars_flatten, hnr]
      have e2 : Term.wsum 𝐯 (Dt.term 𝐊) = nVars tmt := by rw [← nVars_flatten, hnt]
      have e3 : nVars (dupCupPiece Cat ws s (Cat.wrapOcc ws (lg i j) kd [Cat.colourLetter s false]
          [Cat.colourLetter s false, Cat.colourLetter s false])).expr =
          nVars (Cat.wrapOcc ws (lg i j) kd [Cat.colourLetter s false]
            [Cat.colourLetter s false, Cat.colourLetter s false]) := by
        simp [dupCupPiece, nVars, CExpr.varKinds]
      refine ⟨hjr, ?_, fun o pre vb x v hx => ?_⟩
      · rw [nVars_flatten]
        simp only [eqDisc, Disc.term, Body.term, Term.wsum, e1, e2]
        simp only [pieceVars, e3]
        simp [nVars, CExpr.varKinds]
      · simp only [varLetters, List.mem_append] at hx
        simp only [detForestImg, htj, hrj, Option.map_some, Option.getD_some]
        rcases hx with hx | hx | hx
        · obtain ⟨h1, h2, -⟩ := varLetters_bounds_gen _ vb o x v hx
          rw [hlc] at h2
          refine ⟨[Step.compL, Step.tens_r, Step.tens_l], x.1 - o, dupCupPiece Cat ws s (Cat.wrapOcc ws (lg i j) kd
            [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]), v - vb, ?_, ?_, ?_, ?_⟩
          · rw [ite_eq_left ⟨h1, h2⟩]
          · simp [eqDisc, Disc.term, Term.sub]
          · intro vb' o'
            have := varLetters_shift_mem hx vb' o'
            simp only [dupCupPiece, varLetters, List.mem_append]
            exact Or.inl this
          · simp [eqDisc, Disc.term, Term.wpre, Term.wsum]
        · rw [hlc] at hx
          obtain ⟨h1, h2, h3⟩ := varLetters_bounds_gen _ _ _ x v hx
          obtain ⟨q, dl, a, mA, hq, hs, hv, hw⟩ := hrr (o + 6) (pre ++ [Step.compR, Step.tens_l]) _ x v hx
          refine ⟨[Step.compR, Step.tens_l] ++ q, dl, a, mA, ?_, ?_, hv, ?_⟩
          · rw [ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
            simpa using hq
          · simpa [eqDisc, Disc.term, Body.term, Term.sub] using hs
          · simp only [eqDisc, Disc.term, Body.term, List.cons_append, List.nil_append, Term.wpre, Term.wsum]
            simp only [pieceVars, e3]
            simp only [nVars, CExpr.varKinds, List.length_append, List.length_nil] at hw h3 ⊢
            omega
        · rw [hlc] at hx
          obtain ⟨h1, h2, h3⟩ := varLetters_bounds_gen _ _ _ x v hx
          obtain ⟨q, dl, a, mA, hq, hs, hv, hw⟩ := hrt (o + 6 + leafCount tmr)
            (pre ++ [Step.compR, Step.tens_r, Step.tens_l]) _ x v hx
          refine ⟨[Step.compR, Step.tens_r, Step.tens_l] ++ q, dl, a, mA, ?_, ?_, hv, ?_⟩
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            simpa using hq
          · simpa [eqDisc, Disc.term, Body.term, Term.sub] using hs
          · simp only [eqDisc, Disc.term, Body.term, List.cons_append, List.nil_append, Term.wpre, Term.wsum, e1]
            simp only [pieceVars, e3]
            simp only [nVars, CExpr.varKinds, List.length_append, List.length_nil] at hw h3 ⊢
            omega
end

end Tree

end SymPlGH.Paper.Section14Composite
