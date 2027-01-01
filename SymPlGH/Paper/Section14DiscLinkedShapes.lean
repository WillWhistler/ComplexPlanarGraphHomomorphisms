module

public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14RecordPlusValueTrees
public import SymPlGH.Paper.Section14RecordPlusValueLaws

/-!
# The shapes of the parts of the fixed tensors, the detached trees and the maps of rotated forms (Section 14.10,
Lemma 14.55)

The parts of a fixed tensor, of a fixed map, of a map of a detached tree and of a map of a rotated form have their blocks
and their shapes (`NodeFacts`), at the legs of the discs: the local tensors are blocks, the last local tensor of a
detached tree, its listed readouts with the loop passing their strings and its equality tensors with the cup of the
colour; the crossings, cups and pairings are expressions of identities, cups, caps and crossings; the strings are on
listed letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Listed letters -/

theorem listed_dualWord' {X : Word} (h : Cat.Listed X) : Cat.Listed (WordNode.dualWord X) := fun a ha => by
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact Cat.letters_dual b (h b hb)

theorem listed_portWordAt' (hL : Cat.WordsListed ws) (p : ℕ × Bool) :
    Cat.Listed (portWordAt (Cat.plusProgram ws) p) := by
  unfold portWordAt
  split_ifs
  · exact listed_dualWord' Cat (fun a ha => hL _ a ha)
  · exact fun a ha => hL _ a ha

theorem listed_pws' (hL : Cat.WordsListed ws) (ps : List (ℕ × Bool)) : Cat.Listed (Cat.pws ws ps) := fun a ha => by
  simp only [PlusCatalogue.pws, List.mem_flatMap] at ha
  obtain ⟨p, -, hp⟩ := ha
  exact listed_portWordAt' Cat ws hL p a hp

/-! ## Expressions without blocks -/

theorem blocksOf_idPorts : ∀ ps : List (ℕ × Bool), BlocksOf (fun _ => False) (Cat.idPorts ws ps)
  | [] => .identity _
  | [_] => .identity _
  | _ :: _ :: ps => .tensor (.identity _) (blocksOf_idPorts (_ :: ps))

theorem blocksOf_capPorts : ∀ ps : List (ℕ × Bool), BlocksOf (fun _ => False) (Cat.capPorts ws ps)
  | [] => .identity _
  | [_] => .cap _
  | _ :: _ :: ps => .comp (.tensor (blocksOf_idPorts Cat ws _) (.tensor (.cap _) (blocksOf_idPorts Cat ws _)))
      (blocksOf_capPorts (_ :: ps))

theorem blocksOf_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool),
    BlocksOf (fun _ => False) (Cat.crossLeftRev ws s c ps)
  | [] => .identity _
  | _ :: rest => .comp (.tensor (blocksOf_idPorts Cat ws _) (.table _ _ _))
      (.tensor (blocksOf_crossLeftRev s c rest) (.identity _))

theorem blocksOf_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool),
    BlocksOf (fun _ => False) (Cat.crossRight ws s c ps)
  | [] => .identity _
  | _ :: ps => .comp (.tensor (.comp (.tensor (.cup _) (.tensor (.identity _) (.identity _)))
        (.comp (.tensor (.identity _) (.tensor (.table _ _ _) (.identity _)))
          (.tensor (.identity _) (.tensor (.identity _) (.cap _))))) (blocksOf_idPorts Cat ws ps))
      (.tensor (.identity _) (blocksOf_crossRight s c ps))

theorem blocksOf_crossDualExpr (s : Bool) (ps : List (ℕ × Bool)) :
    BlocksOf (fun _ => False) (crossDualExpr Cat ws s ps) :=
  .comp (.tensor (.identity _) (.tensor (blocksOf_idPorts Cat ws ps) (.cup _)))
    (.comp (.tensor (.identity _) (.tensor (blocksOf_crossLeftRev Cat ws s false _) (.identity _)))
      (.tensor (.cap _) (.tensor (blocksOf_idPorts Cat ws ps) (.identity _))))

/-! ## The sides of a block -/

theorem readsAt_src_length {lg : ℕ → Letter → CExpr P.R.signature} (hf : LegForm Cat ws lg) :
    ∀ (w : Word), Cat.Listed w → ∀ off o,
      (runSrc (Cat.plusProgram ws) (Cat.readsAt ws lg off w) o).length = w.length
  | [], _, off, o => by
      simp [PlusCatalogue.readsAt, runSrc, lettersAt, portWordAt, PlusCatalogue.word_emptyAddr]
  | a :: w, hw, off, o => by
      simp only [PlusCatalogue.readsAt, runSrc, List.length_append, List.length_cons]
      rw [LegForm.src_length Cat ws hf (hw a (by simp)), readsAt_src_length hf w (fun b hb => hw b (by simp [hb]))]
      omega

theorem readsAt_tgt_length {lg : ℕ → Letter → CExpr P.R.signature} (hf : LegForm Cat ws lg) :
    ∀ (w : Word), Cat.Listed w → ∀ off o,
      (runTgt (Cat.plusProgram ws) (Cat.readsAt ws lg off w) o).length = w.length
  | [], _, off, o => by
      simp [PlusCatalogue.readsAt, runTgt, lettersAt, portWordAt, PlusCatalogue.word_emptyAddr]
  | a :: w, hw, off, o => by
      simp only [PlusCatalogue.readsAt, runTgt, List.length_append, List.length_cons]
      rw [LegForm.tgt_length Cat ws hf (hw a (by simp)), readsAt_tgt_length hf w (fun b hb => hw b (by simp [hb]))]
      omega

theorem wrapOcc_src_length {lg : ℕ → Letter → CExpr P.R.signature} {k : Fin P.R.signature.coupons} {u v : Word}
    (h : BlockLegsOK Cat ws lg u v) (o : ℕ) :
    (runSrc (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) o).length = u.length := by
  simp only [PlusCatalogue.wrapOcc, runSrc]
  exact readsAt_src_length Cat ws h.2.1 u h.2.2.1 0 o

theorem wrapOcc_tgt_length {lg : ℕ → Letter → CExpr P.R.signature} {k : Fin P.R.signature.coupons} {u v : Word}
    (h : BlockLegsOK Cat ws lg u v) (o : ℕ) :
    (runTgt (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) o).length = v.length := by
  simp only [PlusCatalogue.wrapOcc, runTgt]
  exact readsAt_tgt_length Cat ws h.2.1 v h.2.2.2 _ _

theorem pieceShape_block {lg : ℕ → Letter → CExpr P.R.signature} {k : Fin P.R.signature.coupons} {u v : Word}
    (h : BlockLegsOK Cat ws lg u v) : PieceShape Cat ws ⟨.local, Cat.wrapOcc ws lg k u v, u, v⟩ :=
  ⟨fun _ => ⟨.block _ _ _ _ h, wrapOcc_src_length Cat ws h 0, wrapOcc_tgt_length Cat ws h 0, .block _ _ _ _ h⟩,
    fun hk => absurd rfl hk, h.2.2.1, h.2.2.2⟩

/-! ## The shapes of the discs -/

variable {Cat ws}

theorem atomShapes_local {p : Word} {l : Term Letter (Piece P)} {b : Body Letter (Piece P)}
    (hl : AtomShapes Cat ws l) (hb : AtomShapes Cat ws (Body.term (plusKinds Cat ws) b)) :
    AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (.local p (some l) b)) := by
  simp only [Disc.term]; exact atomShapes_comp Cat ws hl hb

theorem atomShapes_body_nil : AtomShapes Cat ws (Body.term (plusKinds Cat ws) (.nil : Body Letter (Piece P))) := by
  simp only [Body.term]; exact atomShapes_ident Cat ws Cat.listed_nil

theorem atomShapes_body_disc {d : Disc Letter (Piece P)} {r : Body Letter (Piece P)}
    (hd : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) d))
    (hr : AtomShapes Cat ws (Body.term (plusKinds Cat ws) r)) :
    AtomShapes Cat ws (Body.term (plusKinds Cat ws) (.disc d r)) := by
  simp only [Body.term]; exact atomShapes_tensor Cat ws hd hr

theorem atomShapes_body_leg {w : Word} {r : Body Letter (Piece P)} (hw : Cat.Listed w)
    (hr : AtomShapes Cat ws (Body.term (plusKinds Cat ws) r)) :
    AtomShapes Cat ws (Body.term (plusKinds Cat ws) (.leg w r)) := by
  simp only [Body.term]; exact atomShapes_tensor Cat ws (atomShapes_ident Cat ws hw) hr

theorem atomShapes_wrapD {p X : Word} {chi : Term Letter (Piece P)} {d : Disc Letter (Piece P)} (hp : Cat.Listed p)
    (hX : Cat.Listed X) (hc : AtomShapes Cat ws chi) (hd : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) d)) :
    AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (.wrap p X chi d)) := by
  have hX' : Cat.Listed (dualStr (plusKinds Cat ws) X) := by rw [dualStr_eq]; exact listed_dualWord' Cat hX
  simp only [Disc.term]
  exact atomShapes_comp Cat ws (atomShapes_tensor Cat ws (atomShapes_ident Cat ws hp)
      (atomShapes_atom Cat ws (pieceShape_cup Cat ws hX)))
    (atomShapes_comp Cat ws (atomShapes_tensor Cat ws hc (atomShapes_ident Cat ws hX'))
      (atomShapes_tensor Cat ws (atomShapes_ident Cat ws hX)
        (atomShapes_tensor Cat ws hd (atomShapes_ident Cat ws hX'))))

theorem atomShapes_pairing {d : Disc Letter (Piece P)} {L Y R : Word} {pp : Piece P}
    (hd : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) d)) (hL : Cat.Listed L) (hR : Cat.Listed R)
    (hp : PieceShape Cat ws pp) : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (.pairing d L Y R pp)) := by
  simp only [Disc.term]
  exact atomShapes_comp Cat ws hd (atomShapes_tensor Cat ws (atomShapes_ident Cat ws hL)
    (atomShapes_tensor Cat ws (atomShapes_atom Cat ws hp) (atomShapes_ident Cat ws hR)))

variable (Cat ws)

theorem nodeShapes_ofDisc {Δ : Disc Letter (Piece P)} (hs : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) Δ)) :
    NodeShapes Cat ws (discParts Δ) := by
  refine ⟨fun Δ' h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [discParts, Option.some.injEq] at h'; subst h'; exact hs
  · simp only [discParts, Option.some.injEq] at h'; subst h'
    exact atomShapes_body_disc hs atomShapes_body_nil
  · simp [discParts] at h'

/-- **The parts of a disc that is no local tensor in a port have their blocks and shapes** when the disc has. -/
theorem nodeFacts_ofDisc {Δ : Disc Letter (Piece P)} (hb : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) Δ))
    (hs : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) Δ)) : NodeFacts Cat ws (discParts Δ) := by
  refine ⟨nodeBlocks_discParts Cat ws hb, fun Δ' h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [discParts, Option.some.injEq] at h'; subst h'; exact hs
  · simp only [discParts, Option.some.injEq] at h'; subst h'
    exact atomShapes_body_disc hs atomShapes_body_nil
  · simp [discParts] at h'

/-! ## The parts of the detached trees -/

section DetPieces

theorem listed_colourPair (s : Bool) : Cat.Listed [Cat.colourLetter s true, Cat.colourLetter s false] := by
  simp [Cat.colourLetter_mem]

theorem pieceShape_crossPiece (hL : Cat.WordsListed ws) (s : Bool) (ps : List (ℕ × Bool)) :
    PieceShape Cat ws (crossPiece Cat ws s ps) :=
  ⟨fun h => by simp [crossPiece] at h, fun _ => blocksOf_crossRight Cat ws s false ps,
    Cat.listed_cons.mpr ⟨Cat.colourLetter_mem s false, listed_pws' Cat ws hL ps⟩,
    Cat.listed_append.mpr ⟨listed_pws' Cat ws hL ps, by simp [Cat.colourLetter_mem]⟩⟩

theorem pieceShape_crossDualPiece (hL : Cat.WordsListed ws) (s : Bool) (ps : List (ℕ × Bool)) :
    PieceShape Cat ws (crossDualPiece Cat ws s ps) :=
  ⟨fun h => by simp [crossDualPiece] at h, fun _ => blocksOf_crossDualExpr Cat ws s ps,
    Cat.listed_cons.mpr ⟨Cat.colourLetter_mem s true, listed_pws' Cat ws hL ps⟩,
    Cat.listed_append.mpr ⟨listed_pws' Cat ws hL ps, by simp [Cat.colourLetter_mem]⟩⟩

theorem pieceShape_colourCap (s : Bool) : PieceShape Cat ws (colourCapPiece Cat ws s) :=
  ⟨fun h => by simp [colourCapPiece] at h, fun _ => .cap _, listed_colourPair Cat s, Cat.listed_nil⟩

theorem atomShapes_chiTerm (hL : Cat.WordsListed ws) (s : Bool) (ps : List (ℕ × Bool)) :
    AtomShapes Cat ws (chiTerm Cat ws s ps) :=
  atomShapes_comp Cat ws (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (listed_colourPair Cat s))
      (atomShapes_atom Cat ws (pieceShape_crossPiece Cat ws hL s ps)))
    (atomShapes_comp Cat ws (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem]))
        (atomShapes_tensor Cat ws (atomShapes_atom Cat ws (pieceShape_crossPiece Cat ws hL s ps))
          (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem]))))
      (atomShapes_tensor Cat ws (atomShapes_atom Cat ws (pieceShape_crossDualPiece Cat ws hL s ps))
        (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem]))))

theorem atomShapes_crossWraps (hL : Cat.WordsListed ws) (s : Bool) : ∀ (rs : List (ℕ × Bool))
    (D : Disc Letter (Piece P)), AtomShapes Cat ws (Disc.term (plusKinds Cat ws) D) →
      AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (crossWraps Cat ws s rs D))
  | [], D, h => h
  | r :: rs, D, h => atomShapes_wrapD (by simp [detPort, Cat.colourLetter_mem]) (listed_pws' Cat ws hL _)
      (atomShapes_chiTerm Cat ws hL s _) (atomShapes_crossWraps hL s rs D h)

theorem pieceShape_readCapPiece {lg : ℕ → Letter → CExpr P.R.signature} {kk : Fin P.R.signature.coupons}
    {s : Bool} {k p : ℕ} (h : BlockLegsOK Cat ws lg [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))
    (hp : p < ws.length) (hsp : Cat.wl (Cat.readoutWire s k) = WordNode.dualWord (Cat.flatW (ws.word p))) :
    PieceShape Cat ws (readCapPiece Cat ws s k p
      (Cat.wrapOcc ws lg kk [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)))) := by
  have hq : ∀ q ∈ [(Cat.flatAddr ws p, true)], q.1 < Cat.n1 ws := fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact flatAddr_lt_n1_of Cat ws hp
  refine ⟨fun _ => ⟨.comp (.tensor (.identity _) (.comp (.tensor (.block _ _ _ _ h) (.identity _))
      (startBlocks_crossLeft Cat ws _ _ _ hq))) (.tensor (.cap _) (.identity _)), ?_, ?_,
    .readCap _ _ _ _ _ h hp (by rw [hsp]; simp [WordNode.dualWord])⟩, fun hk => absurd rfl hk, ?_, ?_⟩
  · simp only [readCapPiece, readPiece, runSrc, List.length_append, wrapOcc_src_length Cat ws h]
    simp [lettersAt, word_colourPort, detPort]
  · simp only [readCapPiece, runTgt, List.length_append]
    rw [port_flat hp, hsp]
    simp [lettersAt]
  · simp only [readCapPiece, detPort]
    exact Cat.listed_cons.mpr ⟨Cat.colourLetter_mem s true, Cat.listed_cons.mpr ⟨Cat.colourLetter_mem s false,
      Cat.listed_cons.mpr ⟨Cat.colourLetter_mem s false, Cat.listed_nil⟩⟩⟩
  · simp only [readCapPiece]
    exact fun a ha => Cat.wl_listed _ a ha

theorem pieceShape_dupCup {lg : ℕ → Letter → CExpr P.R.signature} {kk : Fin P.R.signature.coupons} {s : Bool}
    (h : BlockLegsOK Cat ws lg [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]) :
    PieceShape Cat ws (dupCupPiece Cat ws s
      (Cat.wrapOcc ws lg kk [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false])) := by
  refine ⟨fun _ => ⟨.comp (.block _ _ _ _ h) (.tensor (.identity _) (.tensor (.cup _) (.identity _))), ?_, ?_,
    .dupCup _ _ _ h⟩, fun hk => absurd rfl hk, ?_, ?_⟩
  · simp only [dupCupPiece, runSrc, wrapOcc_src_length Cat ws h]
  · simp [dupCupPiece, runTgt, lettersAt, word_colourPort]
  · simp [dupCupPiece, Cat.colourLetter_mem]
  · simp [dupCupPiece, Cat.colourLetter_mem]

theorem pieceShape_top {lg₀ lg₁ lg₂ : ℕ → Letter → CExpr P.R.signature} {k₀ k₁ k₂ : Fin P.R.signature.coupons}
    {s : Bool} {U : Word} (h₀ : BlockLegsOK Cat ws lg₀ U [Cat.colourLetter s true, Cat.colourLetter s false])
    (h₁ : BlockLegsOK Cat ws lg₁ [] [Cat.colourLetter s false])
    (h₂ : BlockLegsOK Cat ws lg₂ [Cat.colourLetter s true, Cat.colourLetter s false] []) :
    PieceShape Cat ws (topPiece Cat ws s U (Cat.wrapOcc ws lg₀ k₀ U [Cat.colourLetter s true, Cat.colourLetter s false])
        (Cat.wrapOcc ws lg₁ k₁ [] [Cat.colourLetter s false])
        (Cat.wrapOcc ws lg₂ k₂ [Cat.colourLetter s true, Cat.colourLetter s false] [])) := by
  refine ⟨fun _ => ⟨.comp (.block _ _ _ _ h₀) (.comp (.tensor (.identity _) (.tensor (.block _ _ _ _ h₁) (.identity _)))
      (.tensor (.comp (.tensor (.identity _) (.cup _)) (.tensor (.block _ _ _ _ h₂) (.identity _)))
        (.tensor (.identity _) (.identity _)))), ?_, ?_, .top _ _ _ _ _ _ _ _ h₀ h₁ h₂⟩, fun hk => absurd rfl hk, ?_, ?_⟩
  · simp only [topPiece, runSrc, wrapOcc_src_length Cat ws h₀]
  · simp only [topPiece, runTgt, List.length_append, wrapOcc_tgt_length Cat ws h₂]
    simp [lettersAt, word_colourPort, detPort]
  · simp only [topPiece]; exact h₀.2.2.1
  · simp [topPiece, detPort, Cat.colourLetter_mem]

end DetPieces

/-! ## The shapes of the detached trees -/

section DetShapes

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ)

theorem occAt_eq_wrapOcc {j : ℕ} {k : Option (Fin P.R.signature.coupons)} {u v : Word} {x : CExpr P.R.signature}
    (h : Cat.occAt ws leg i j k u v = some x) : ∃ kk, k = some kk ∧ x = Cat.wrapOcc ws (leg i j) kk u v := by
  simp only [PlusCatalogue.occAt, Option.map_eq_some_iff] at h
  obtain ⟨kk, rfl, rfl⟩ := h
  exact ⟨kk, rfl, rfl⟩

theorem atomShapes_detRead (hL : Cat.WordsListed ws) (hB : Backward ws) (s : Bool) (k j : ℕ)
    (hR : BlockLegsOK Cat ws (leg i j) [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k))) :
    ∀ (d p : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      p < ws.length → Cat.ReadSpell ws s k d p → AtomShapes Cat ws (Disc.term (plusKinds Cat ws) D)
  | 0, p, G, D, hD, hp, hsp => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, he, rfl⟩ := hD
      obtain ⟨kk, -, rfl⟩ := occAt_eq_wrapOcc Cat ws leg i he
      have hwl : Cat.Listed (Cat.wl (Cat.readoutWire s k)) := fun a ha => Cat.wl_listed _ a ha
      exact atomShapes_local (atomShapes_atom Cat ws (pieceShape_readCapPiece Cat ws hR hp hsp))
        (atomShapes_body_leg hwl atomShapes_body_nil)
  | d + 1, p, G, D, hD, hp, hsp => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, hxz, D', hD', rfl⟩ := hD
      obtain ⟨-, -, hz⟩ := readoutSplit_lt hB hxz
      exact atomShapes_crossWraps Cat ws hL s _ _
        (atomShapes_detRead hL hB s k j hR d xz.2 _ D' hD' hz (hsp xz hxz).2)

mutual
theorem atomShapes_detTree (hL : Cat.WordsListed ws) (hB : Backward ws) (s : Bool)
    (hdup : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false]) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (D, j') → t.NodesBelow ws.length → t.SpellsV Cat ws s →
      (∀ e ∈ (RTree.localWords Cat s t j).1, BlockLegsOK Cat ws (leg i e.1) e.2.1 e.2.2) →
      j' = (RTree.localWords Cat s t j).2 ∧ AtomShapes Cat ws (Disc.term (plusKinds Cat ws) D)
  | .equality cs, j, G, D, j', hD, hb, hsp, hT => by
      simp only [detTree] at hD
      simp only [RTree.localWords] at hT ⊢
      exact atomShapes_detForest hL hB s hdup cs j G D j' hD hb hsp hT
  | .crossing _ p inv c, j, G, D, j', hD, hb, hsp, hT => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdd
      obtain ⟨-, hbc⟩ := hb
      simp only [RTree.localWords] at hT ⊢
      obtain ⟨h1, h2⟩ := atomShapes_detTree hL hB s hdup c j _ dc.1 dc.2 hdc hbc hsp hT
      exact ⟨h1, atomShapes_crossWraps Cat ws hL s _ _ h2⟩
  | .readout _ k p d, j, G, D, j', hD, hb, hsp, hT => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, rfl⟩ := hD
      simp only [RTree.localWords, List.mem_singleton, forall_eq] at hT ⊢
      exact ⟨trivial, atomShapes_detRead Cat ws leg i hL hB s k j hT d p G D' hD' hb hsp⟩
  | .corner _, j, G, D, j', hD, _, _, _ => by simp [detTree] at hD

theorem atomShapes_detForest (hL : Cat.WordsListed ws) (hB : Backward ws) (s : Bool)
    (hdup : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter s false]
      [Cat.colourLetter s false, Cat.colourLetter s false]) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (D, j') → cs.NodesBelow ws.length → cs.SpellsV Cat ws s →
      (∀ e ∈ (RForest.localWords Cat s cs j).1, BlockLegsOK Cat ws (leg i e.1) e.2.1 e.2.2) →
      j' = (RForest.localWords Cat s cs j).2 ∧ AtomShapes Cat ws (Disc.term (plusKinds Cat ws) D)
  | .nil, j, G, D, j', hD, _, _, _ => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD, hb, hsp, hT => by
      simp only [detForest] at hD
      simp only [RForest.localWords] at hT ⊢
      exact atomShapes_detTree hL hB s hdup t j G D j' hD hb.1 hsp.1 hT
  | .cons t (.cons t' rest), j, G, D, j', hD, hb, hsp, hT => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, hdp, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hDD
      simp only [RForest.localWords, List.mem_cons, List.mem_append, forall_eq_or_imp] at hT ⊢
      obtain ⟨ht1, ht2⟩ := atomShapes_detTree hL hB s hdup t (j + 1) _ tj.1 tj.2 htj hb.1 hsp.1
        (fun e he => hT.2 e (Or.inl he))
      obtain ⟨hr1, hr2⟩ := atomShapes_detForest hL hB s hdup (.cons t' rest) tj.2 G rj.1 rj.2 hrj hb.2 hsp.2
        (fun e he => hT.2 e (Or.inr (by rw [← ht1]; exact he)))
      refine ⟨by rw [hr1, ht1], ?_⟩
      obtain ⟨kk, -, rfl⟩ := occAt_eq_wrapOcc Cat ws leg i hdp
      simp only [eqDisc]
      exact atomShapes_local (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem]))
          (atomShapes_tensor Cat ws (atomShapes_atom Cat ws (pieceShape_dupCup Cat ws (hdup j)))
            (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem]))))
        (atomShapes_body_disc hr2 (atomShapes_body_disc ht2 atomShapes_body_nil))
end

/-- **The disc of a detached tree has the shapes of its parts.** -/
theorem atomShapes_detachedDisc (hL : Cat.WordsListed ws) (hB : Backward ws) {m : Letter} {t : RTree} {G : List ℕ}
    {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) (hb : t.NodesBelow ws.length)
    (hsp : t.SpellsV Cat ws (Cat.side m))
    (hincl : BlockLegsOK Cat ws (leg i 0) (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false])
    (hone : BlockLegsOK Cat ws (leg i 1) [] [Cat.colourLetter (Cat.side m) false])
    (htwo : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])
    (hdup : ∀ j, BlockLegsOK Cat ws (leg i j) [Cat.colourLetter (Cat.side m) false]
      [Cat.colourLetter (Cat.side m) false, Cat.colourLetter (Cat.side m) false])
    (hT : ∀ e ∈ (RTree.localWords Cat (Cat.side m) t 2).1, BlockLegsOK Cat ws (leg i e.1) e.2.1 e.2.2) :
    AtomShapes Cat ws (Disc.term (plusKinds Cat ws) Δ) := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, hi, one, ho, dt, hdt, two, htw, rfl⟩ := hΔ
  obtain ⟨k₀, -, rfl⟩ := occAt_eq_wrapOcc Cat ws leg i hi
  obtain ⟨k₁, -, rfl⟩ := occAt_eq_wrapOcc Cat ws leg i ho
  obtain ⟨k₂, -, rfl⟩ := occAt_eq_wrapOcc Cat ws leg i htw
  obtain ⟨-, hd⟩ := atomShapes_detTree Cat ws leg i hL hB _ hdup t 2 G dt.1 dt.2 hdt hb hsp hT
  exact atomShapes_local (atomShapes_atom Cat ws (pieceShape_top Cat ws hincl hone (htwo dt.2)))
    (atomShapes_body_disc hd atomShapes_body_nil)

end DetShapes

/-! ## The fixed tensors -/

theorem nodeShapes_localParts {lg : ℕ → Letter → CExpr P.R.signature} {kk : Fin P.R.signature.coupons} {U V : Word}
    (h : BlockLegsOK Cat ws lg U V) : NodeShapes Cat ws (localParts (Cat.wrapOcc ws lg kk U V) U V) := by
  have ha : AtomShapes Cat ws (.atom (localPiece (Cat.wrapOcc ws lg kk U V) U V)) :=
    atomShapes_atom Cat ws (pieceShape_block Cat ws h)
  have hd : AtomShapes Cat ws (Disc.term (plusKinds Cat ws)
      (.local U (some (.atom (localPiece (Cat.wrapOcc ws lg kk U V) U V))) (.leg V .nil))) :=
    atomShapes_local ha (atomShapes_body_leg h.2.2.2 atomShapes_body_nil)
  refine ⟨fun Δ h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [localParts, Option.some.injEq] at h'; subst h'; exact hd
  · simp only [localParts, Option.some.injEq] at h'; subst h'
    exact atomShapes_body_disc hd atomShapes_body_nil
  · simp only [localParts, Option.some.injEq] at h'; subst h'; exact ha

variable (K : RecordKit) (r : Record)

/-- **The parts of a fixed tensor have their blocks and shapes**, at the legs of the discs. -/
theorem nodeFacts_fixed {i t : ℕ} {s g : List ℕ} (he : r.exprs[i]? = some (.fixed t s g))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) :
    NodeFacts Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.fixed t s g)) := by
  refine ⟨nodeBlocks_fixed Cat K r he legs G env, ?_⟩
  simp only [nodeParts]
  split
  · rename_i x hx
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
    obtain ⟨kk, hk, rfl⟩ := hx
    have hw : Record.legWords Cat K r i 0 =
        some (Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g)) := by
      unfold Record.legWords; rw [exprs_getD_of_get he]; simp [hk]
    exact nodeShapes_localParts Cat r.program (legsOK_discLeg Cat K r (legStarts_of_legWords Cat K hw)
      (flatW_in_letters Cat _) (flatW_in_letters Cat _))
  · exact (nodeFacts_none Cat r.program).2

/-- **The parts of a fixed map have their blocks and shapes**, at the legs of the discs. -/
theorem nodeFacts_fixedMap {i t : ℕ} {s g : List ℕ} (he : r.exprs[i]? = some (.fixedMap t s g))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) :
    NodeFacts Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.fixedMap t s g)) := by
  refine ⟨nodeBlocks_fixedMap Cat K r he legs G env, ?_⟩
  simp only [nodeParts]
  split
  · rename_i x hx
    simp only [PlusCatalogue.occSelAt, PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
    obtain ⟨kk, hk, rfl⟩ := hx
    have hw : Record.legWords Cat K r i 0 =
        some (Cat.flatW (legWord r.program s), Cat.flatW (legWord r.program g)) := by
      unfold Record.legWords; rw [exprs_getD_of_get he]; simp [hk]
    exact nodeShapes_localParts Cat r.program (legsOK_discLeg Cat K r (legStarts_of_legWords Cat K hw)
      (flatW_in_letters Cat _) (flatW_in_letters Cat _))
  · exact (nodeFacts_none Cat r.program).2

/-! ## The detached trees -/

/-- **The parts of a map of a detached tree have their blocks and shapes**, at the legs of the discs. -/
theorem nodeFacts_detached (hL : Cat.WordsListed r.program) (hB : Backward r.program) {i : ℕ} {t : RTree} {w : ℕ}
    (he : r.exprs[i]? = some (.detached t w)) (hb : t.NodesBelow r.program.length)
    (hsp : ∀ m, (K.detached t r.program w).src = [m] → t.SpellsV Cat r.program (Cat.side m))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) :
    NodeFacts Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.detached t w)) := by
  refine ⟨nodeBlocks_detached Cat K r hB he hb legs G env, ?_⟩
  have hi := exprs_getD_of_get he
  simp only [nodeParts]
  split
  · rename_i m hm
    split
    · rename_i Δ hΔ
      have hs : AtomShapes Cat r.program (Disc.term (plusKinds Cat r.program) Δ) := by
        refine atomShapes_detachedDisc Cat r.program _ i hL hB hΔ hb (hsp m hm) ?_ ?_ ?_ ?_ ?_
        · have hw : Record.legWords Cat K r i 0 =
              some (Cat.wl m, [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false]) := by
            unfold Record.legWords; rw [hi]; simp only [hm]; rfl
          exact legsOK_discLeg Cat K r (legStarts_of_legWords Cat K hw) (fun a ha => Cat.wl_listed m a ha)
            (fun a ha => by
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
              rcases ha with ha | ha <;> rw [ha] <;> exact colourLetter_in_letters Cat _ _)
        · exact legsOK_discLeg_colour Cat K r (by simp)
            (fun a ha => by simp only [List.mem_singleton] at ha; exact ⟨_, _, ha⟩)
        · intro j
          exact legsOK_discLeg_colour Cat K r (fun a ha => by
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> exact ⟨_, _, rfl⟩) (by simp)
        · intro j
          exact legsOK_discLeg_colour Cat K r (fun a ha => by simp only [List.mem_singleton] at ha; exact ⟨_, _, ha⟩)
            (fun a ha => by
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl <;> exact ⟨_, _, rfl⟩)
        · intro e hmem
          have hl := localWords_listed Cat _ t 2 e hmem
          exact legsOK_discLeg Cat K r (legStarts_of_legWords Cat K (legWords_of_mem_localWords Cat K r hi hm hmem))
            hl.1 hl.2
      exact nodeShapes_ofDisc Cat r.program hs
    · exact (nodeFacts_none Cat r.program).2
  · exact (nodeFacts_none Cat r.program).2

/-! ## The maps of rotated forms -/

section RotShapes

variable {Cat} in
/-- The parts of a side of a rotation have their shapes. -/
def SideShapes (ws : WordProgram) : Option (RotSide P) → Prop
  | none => True
  | some sp => PieceShape Cat ws sp.incl ∧ PieceShape Cat ws sp.adj

theorem rotSideColours_listed (o : Option (RotSide P)) : Cat.Listed (rotSideColours Cat o) := by
  cases o with
  | none => exact Cat.listed_nil
  | some sp => simp [rotSideColours, colourPair, Cat.colourLetter_mem]

theorem atomShapes_sideChi (hL : Cat.WordsListed ws) (q : ℕ × Bool) :
    ∀ o : Option (RotSide P), AtomShapes Cat ws (sideChi Cat ws q o)
  | none => atomShapes_ident Cat ws (listed_pws' Cat ws hL _)
  | some sp => atomShapes_comp Cat ws (atomShapes_tensor Cat ws
        (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem]))
        (atomShapes_atom Cat ws (pieceShape_crossPiece Cat ws hL _ _)))
      (atomShapes_tensor Cat ws (atomShapes_atom Cat ws (pieceShape_crossDualPiece Cat ws hL _ _))
        (atomShapes_ident Cat ws (by simp [Cat.colourLetter_mem])))

theorem atomShapes_rotWraps (hL : Cat.WordsListed ws) (oR oL : Option (RotSide P)) :
    ∀ (D : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)), AtomShapes Cat ws (Disc.term (plusKinds Cat ws) Δ) →
      AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (rotWraps Cat ws oR oL D Δ))
  | [], Δ, h => h
  | q :: D, Δ, h => atomShapes_wrapD
      (Cat.listed_append.mpr ⟨rotSideColours_listed Cat oR, rotSideColours_listed Cat oL⟩)
      (listed_pws' Cat ws hL _)
      (atomShapes_comp Cat ws (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (rotSideColours_listed Cat oR))
          (atomShapes_sideChi Cat ws hL q oL))
        (atomShapes_tensor Cat ws (atomShapes_sideChi Cat ws hL q oR)
          (atomShapes_ident Cat ws (rotSideColours_listed Cat oL))))
      (atomShapes_rotWraps hL oR oL D Δ h)

theorem listed_sideSrc {o : Option (RotSide P)} (h : SideShapes (Cat := Cat) ws o) : Cat.Listed (sideSrc o) := by
  cases o with
  | none => exact Cat.listed_nil
  | some sp => exact h.1.2.2.1

theorem listed_sideTgt {o : Option (RotSide P)} (h : SideShapes (Cat := Cat) ws o) : Cat.Listed (sideTgt o) := by
  cases o with
  | none => exact Cat.listed_nil
  | some sp => exact h.2.2.2.2

/-- **The disc of the map of a rotated form has the shapes of its parts**, when the disc of the map of the form and
the inclusions and adjoints of its sides have. -/
theorem atomShapes_rotDisc (hL : Cat.WordsListed ws) {oR oL : Option (RotSide P)}
    (hR : SideShapes (Cat := Cat) ws oR) (hL' : SideShapes (Cat := Cat) ws oL) (c₁ c₂ : List Item)
    {dJ : Disc Letter (Piece P)} (hJ : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) dJ)) :
    AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (rotDisc Cat ws oR oL c₁ c₂ dJ)) := by
  have hloc : ∀ (p : Word) (l : Term Letter (Piece P)) (D : Disc Letter (Piece P)), AtomShapes Cat ws l →
      AtomShapes Cat ws (Disc.term (plusKinds Cat ws) D) →
      AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (.local p (some l) (.disc D .nil))) := fun p l D hl hD =>
    atomShapes_local hl (atomShapes_body_disc hD atomShapes_body_nil)
  have hadjR : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (adjR Cat oR oL dJ)) := by
    cases oR with
    | none => exact hJ
    | some sp => exact hloc _ _ _ (atomShapes_tensor Cat ws (atomShapes_atom Cat ws hR.2)
        (atomShapes_ident Cat ws (listed_sideTgt Cat ws hL'))) hJ
  have hadjL : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ))) := by
    cases oL with
    | none => exact hadjR
    | some sp => exact hloc _ _ _ (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (rotSideColours_listed Cat oR))
        (atomShapes_atom Cat ws hL'.2)) hadjR
  have hw := atomShapes_rotWraps Cat ws hL oR oL (rotPorts Cat ws c₁) _ hadjL
  have hinclL : AtomShapes Cat ws (Disc.term (plusKinds Cat ws)
      (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ))))) := by
    cases oL with
    | none => exact hw
    | some sp => exact hloc _ _ _ (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (rotSideColours_listed Cat oR))
        (atomShapes_atom Cat ws hL'.1)) hw
  have hinclR : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (inclR oR oL
      (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁) (adjL Cat oR oL (adjR Cat oR oL dJ)))))) := by
    cases oR with
    | none => exact hinclL
    | some sp => exact hloc _ _ _ (atomShapes_tensor Cat ws (atomShapes_atom Cat ws hR.1)
        (atomShapes_ident Cat ws (listed_sideSrc Cat ws hL'))) hinclL
  have hY := listed_pws' Cat ws hL (Cat.ports ws c₁)
  refine atomShapes_pairing hinclR Cat.listed_nil
    (Cat.listed_append.mpr ⟨listed_pws' Cat ws hL _, hY⟩) ⟨fun h => by simp at h, fun _ => blocksOf_capPorts Cat ws _,
      Cat.listed_append.mpr ⟨listed_dualWord' Cat hY, hY⟩, Cat.listed_nil⟩

end RotShapes

/-- **The sides of a rotated form have their shapes**, at the legs of the discs. -/
theorem sideShapes_of_spec {i tR tL j k : ℕ} (he : r.exprs[i]? = some (.rotMap tR tL j k)) {ji ja : ℕ} (hji : ji < 2)
    {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o) : SideShapes (Cat := Cat) r.program o := by
  cases o with
  | none => trivial
  | some sp =>
      obtain ⟨a, b, N, x, y, -, -, -, -, ha, -, -, hb, hx, hy, rfl⟩ := h
      have hcol : ∀ c ∈ colourPair Cat (Cat.side a), c ∈ Cat.letters := fun c hc => by
        simp only [colourPair, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | hc <;> rw [hc] <;> exact colourLetter_in_letters Cat _ _
      obtain ⟨kx, -, rfl⟩ := occAt_eq_wrapOcc Cat r.program _ i hx
      obtain ⟨ky, -, rfl⟩ := occAt_eq_wrapOcc Cat r.program _ i hy
      refine ⟨pieceShape_block Cat r.program ?_, pieceShape_block Cat r.program ?_⟩
      · refine legsOK_discLeg Cat K r ?_ (fun c hc => Cat.wl_listed a c hc) hcol
        rw [ha]; exact legStarts_rotMap_incl Cat K he hji _
      · refine legsOK_discLeg Cat K r ?_ hcol (fun c hc => Cat.wl_listed b c hc)
        rw [hb]; exact legStarts_rotMap_adj Cat K he _

/-- **The parts of the map of a rotated form have their blocks and shapes**, at the legs of the discs, when those of
the map of the form have. -/
theorem nodeFacts_rotMap (hL : Cat.WordsListed r.program) {i tR tL j k : ℕ}
    (he : r.exprs[i]? = some (.rotMap tR tL j k))
    (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
    (hJ : NodeFacts Cat r.program (env j)) :
    NodeFacts Cat r.program (nodeParts Cat r.program (Record.discLeg Cat K r) K legs G env i (.rotMap tR tL j k)) := by
  refine ⟨nodeBlocks_rotMap Cat K r he legs G env hJ.1.1, ?_⟩
  simp only [nodeParts]
  split
  · rename_i Δ hΔ
    obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, hd, -, -, -, -, -, -, -, -, -, hsR, hsL, rfl⟩ :=
      rotMapDisc_eq_some Cat r.program _ hΔ
    exact nodeShapes_ofDisc Cat r.program (atomShapes_rotDisc Cat r.program hL
      (sideShapes_of_spec Cat K r he (by omega) hsR) (sideShapes_of_spec Cat K r he (by omega) hsL) _ _
      (hJ.2.1 dJ' hd))
  · exact (nodeFacts_none Cat r.program).2

end SymPlGH.Paper.Section14Composite
