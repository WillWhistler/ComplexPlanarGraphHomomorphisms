module

public import SymPlGH.Paper.Section14RecordPlusLeaves
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusRunsFormGather

/-!
# The letters of the source of an expansion are distinct

The source of an expression reads the letters of the leaves at its left side; only a cap reads one letter twice
(`W^∨ W`). No cap stands at the left side of the expansion of a node (`SrcNoCap`, `srcNoCap_nodePlus`): the
expansion of every node starts with the legs of a local tensor, a cup, an identity, a transport, or the expansion of
an earlier node. So the letters of the source of the expansion of every node are distinct
(`Record.srcLetter_nodeTagged_inj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Local

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **No cap at the left side of an expression**: the source of the expression reads no cap. -/
def SrcNoCap : CExpr S → Prop
  | .comp f _ => SrcNoCap f
  | .tensor f g => SrcNoCap f ∧ SrcNoCap g
  | .cap _ => False
  | _ => True

theorem lettersAt_fst_nodup (o m : ℕ) (b : Bool) : ((lettersAt o m b).map Prod.fst).Nodup := by
  simp only [lettersAt, List.map_map]
  exact List.Nodup.map (fun i j h => by simpa using h) List.nodup_range

/-- **The letters of the source of an expression without a cap at its left side are distinct.** -/
theorem srcNodup_of_noCap : ∀ (c : CExpr S) (o : ℕ), SrcNoCap c → ((runSrc ws c o).map Prod.fst).Nodup
  | .comp f _, o, h => srcNodup_of_noCap f o h
  | .tensor f g, o, h => by
      simp only [runSrc, List.map_append]
      refine List.nodup_append.mpr ⟨srcNodup_of_noCap f o h.1, srcNodup_of_noCap g _ h.2, ?_⟩
      intro a ha b hb hab
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      have h1 := letterAt_range (runSrc_letter (ws := ws) f o p hp)
      have h2 := letterAt_range (runSrc_letter (ws := ws) g _ q hq)
      rw [hab] at h1
      omega
  | .cap _, _, h => h.elim
  | .occ _, o, _ => lettersAt_fst_nodup o _ _
  | .read _, o, _ => lettersAt_fst_nodup o _ _
  | .select _, o, _ => lettersAt_fst_nodup o _ _
  | .table _ _ _, o, _ => lettersAt_fst_nodup o _ _
  | .identity _, o, _ => lettersAt_fst_nodup o _ _
  | .cup _, _, _ => List.nodup_nil

end Local

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

namespace PlusCatalogue

theorem srcNoCap_idPorts : ∀ ps : List (ℕ × Bool), SrcNoCap (Cat.idPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: ps => ⟨trivial, srcNoCap_idPorts (_ :: ps)⟩

theorem srcNoCap_cupPorts : ∀ ps : List (ℕ × Bool), SrcNoCap (Cat.cupPorts ws ps)
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: _ => trivial

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (hleg : ∀ i j o a, SrcNoCap (leg i j o a))
include hleg

theorem srcNoCap_readsAt (i j : ℕ) : ∀ (off : ℕ) (v : Word), SrcNoCap (Cat.readsAt ws (leg i j) off v)
  | _, [] => trivial
  | off, _ :: v => ⟨hleg _ _ _ _, srcNoCap_readsAt i j (off + 1) v⟩

theorem srcNoCap_occAt (i j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) (c : CExpr P.R.signature)
    (h : Cat.occAt ws leg i j k u v = some c) : SrcNoCap c := by
  simp only [occAt, Option.map_eq_some_iff] at h
  obtain ⟨k, -, rfl⟩ := h
  exact srcNoCap_readsAt Cat ws leg hleg i j 0 u

variable (K : RecordKit)

/-- **No cap stands at the left side of the expansion of a node**, given none at the left side of the expansions of
the nodes it reads. -/
theorem srcNoCap_nodePlus (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))
    (henv : ∀ j c, env j = some c → SrcNoCap c) (i : ℕ) :
    ∀ (e : ENode) (c : CExpr P.R.signature), Cat.nodePlus ws leg K legs env i e = some c → SrcNoCap c := by
  intro e c h
  cases e with
  | fixed t s g => exact srcNoCap_occAt Cat ws leg hleg i 0 _ _ _ c h
  | fixedMap t s g => exact srcNoCap_occAt Cat ws leg hleg i 0 _ _ _ c h
  | cup p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | ident p =>
      simp only [nodePlus, Option.some.injEq] at h
      subst h; trivial
  | rotMap tR tL j k =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨xR, hxR, xL, hxL, xJ, hxJ, lR, _, lL, _, lJ, _, cJ, _, cR, _, cL, _, cLt, _, cRt, _, rfl⟩ := h
      exact ⟨srcNoCap_idPorts Cat ws _, srcNoCap_cupPorts Cat ws _⟩
  | juxt a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | mtensor a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨henv _ _ hx, henv _ _ hy⟩
  | apply m a =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      show SrcNoCap x; exact henv _ _ hx
  | mcomp a b =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      show SrcNoCap x; exact henv _ _ hx
  | scalar _ a =>
      simp only [nodePlus] at h
      exact henv _ _ h
  | placeCup p a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      show SrcNoCap x; exact henv _ _ hx
  | rotate a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact srcNoCap_cupPorts Cat ws _
  | close a n p =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, dd, _, rfl⟩ := h
      show SrcNoCap x; exact henv _ _ hx
  | bend a n =>
      simp only [nodePlus, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, la, _, cc, _, rfl⟩ := h
      exact ⟨srcNoCap_cupPorts Cat ws _, srcNoCap_idPorts Cat ws _⟩
  | transport p w inv =>
      simp only [nodePlus] at h
      split at h
      · split at h
        · split at h
          · cases h; exact ⟨trivial, trivial, trivial⟩
          · cases h; trivial
        · cases h
      · split at h
        · cases h; exact ⟨trivial, trivial, trivial⟩
        · cases h
      · cases h
  | detached t w =>
      simp only [nodePlus] at h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨incl, hincl, one, hone, tm, htm, two, htwo, l, _, rfl⟩ := h
        exact srcNoCap_occAt Cat ws leg hleg i 0 _ _ _ incl hincl
      · cases h

theorem srcNoCap_plusFrom (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode),
      (∀ c ∈ acc, ∀ x, c = some x → SrcNoCap x) →
        ∀ c ∈ Cat.plusFrom ws leg K legs i acc es, ∀ x, c = some x → SrcNoCap x
  | _, acc, [], hacc => hacc
  | i, acc, e :: rest, hacc => by
      simp only [plusFrom]
      refine srcNoCap_plusFrom legs (i + 1) _ rest ?_
      intro c hc x hx
      rcases List.mem_append.mp hc with hc | hc
      · exact hacc c hc x hx
      · rw [List.mem_singleton] at hc
        subst hc
        refine srcNoCap_nodePlus Cat ws leg hleg K legs _ ?_ i e x hx
        intro j c' hc'
        have hmem : acc.getD j none ∈ acc ∨ acc.getD j none = none := by
          rcases Nat.lt_or_ge j acc.length with hj | hj
          · left; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · right; exact List.getD_eq_default _ _ hj
        rcases hmem with hm | hm
        · exact hacc _ hm c' hc'
        · rw [hm] at hc'; cases hc'

end PlusCatalogue

variable {Cat}

theorem srcNoCap_legTag (ws : WordProgram) (i j o : ℕ) (a : Letter) : SrcNoCap (Cat.legTag ws i j o a) := trivial

/-- **No cap stands at the left side of the expansion with markers of a node.** -/
theorem Record.srcNoCap_nodeTagged (K : RecordKit) (r : Record) (c : ℕ) :
    SrcNoCap (Record.nodeTagged Cat K r c) := by
  unfold Record.nodeTagged
  cases hx : (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD
      c none with
  | none => trivial
  | some x =>
      have hall := PlusCatalogue.srcNoCap_plusFrom Cat r.program (Cat.legTag r.program)
        (fun i j o a => srcNoCap_legTag (Cat := Cat) r.program i j o a) K (r.exprLegs K) 0 [] r.exprs
        (fun c hc => absurd hc List.not_mem_nil)
      rcases Nat.lt_or_ge c (PlusCatalogue.plusFrom Cat r.program (Cat.legTag r.program) K (r.exprLegs K) 0 []
          r.exprs).length with hl | hl
      · rw [List.getD_eq_getElem _ _ hl] at hx
        exact hall _ (List.getElem_mem hl) x hx
      · rw [List.getD_eq_default _ _ hl] at hx; cases hx

/-- **The letters of the source of a tensor of two expansions are distinct.** -/
theorem Record.srcLetter_tensor_inj (K : RecordKit) (r : Record) (a b : ℕ) (W : WordProgram) :
    ∀ j < (runSrc W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) 0).length,
    ∀ k < (runSrc W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) 0).length,
      srcLetter W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) j =
        srcLetter W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) k → j = k := by
  intro j hj k hk h
  have hnd := srcNodup_of_noCap W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) 0
    ⟨Record.srcNoCap_nodeTagged K r a, Record.srcNoCap_nodeTagged K r b⟩
  unfold srcLetter at h
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at h
  have hj' : j < ((runSrc W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) 0).map
      Prod.fst).length := by simpa using hj
  have hk' : k < ((runSrc W (.tensor (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b)) 0).map
      Prod.fst).length := by simpa using hk
  exact (List.Nodup.getElem_inj_iff hnd (i := j) (j := k) (hi := hj') (hj := hk')).mp (by simpa using h)

end SymPlGH.Paper.Section14Record
