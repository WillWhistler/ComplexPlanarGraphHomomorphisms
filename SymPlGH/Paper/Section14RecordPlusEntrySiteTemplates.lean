module

public import SymPlGH.Paper.Section14RecordPlusEntrySiteNodes
public import SymPlGH.Paper.Section14RecordPlusDecoProgramFold

/-!
# The site streams of the nodes from templates (Section 14.10; Lemma 14.37)

The sites of the comparison of `D⁺` with its evaluation are written node by node as streams of entries
(`SiteEntry`), each entry one token (`siteTok`, read back by `tokSite`). The template of a node (`siteTemplate`) is a
literal stream at a fixed tensor (`fixedSiteLit`: the kept legs of its source and of its occurrence, then the chain of
its outputs), at a transport (one kept variable), at a cup and an identity (empty) and at a detached tree (a given
literal), and the concatenation of the streams of the earlier nodes it reads at every other node. Along the
expressions of a record the streams of the templates read as the sites of the joint recursion (`siteFromT_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {d : ℕ}

/-! ## Entries as tokens -/

/-- An optional number shifted by one, `0` for none. -/
def siteCode : Option ℕ → ℕ
  | none => 0
  | some n => n + 1

/-- The optional number of a code. -/
def codeSite : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

@[simp] theorem codeOpt_optCode (o : Option ℕ) : codeSite (siteCode o) = o := by cases o <;> rfl

/-- An optional label of a code. -/
def codeSiteFin (n : ℕ) : Option (Fin d) := (codeSite n).bind fun m => if h : m < d then some ⟨m, h⟩ else none

@[simp] theorem codeFin_optCode (o : Option (Fin d)) : codeSiteFin (d := d) (siteCode (o.map Fin.val)) = o := by
  cases o with
  | none => rfl
  | some c => simp [codeSiteFin, siteCode, codeSite, c.isLt]

/-- **The token of an entry of a stream of sites.** -/
def siteTok : SiteEntry d → CToken
  | .pub f => (0, siteCode (f.map Fin.val), (0, false), (0, false))
  | .priv b => (1, siteCode b, (0, false), (0, false))

/-- **The entry of a token.** -/
def tokSite (t : CToken) : SiteEntry d :=
  if t.1 = 0 then .pub (codeSiteFin t.2.1) else .priv (codeSite t.2.1)

@[simp] theorem tokSite_siteTok (e : SiteEntry d) : tokSite (siteTok e) = e := by
  cases e <;> simp [siteTok, tokSite]

theorem map_tokSite_siteTok (s : List (SiteEntry d)) : (s.map siteTok).map tokSite = s := by
  simp [List.map_map, Function.comp_def]

/-- **The literal tokens of the sites of one pair.** -/
def siteLit (p : List (Option ℕ) × List (Option (Fin d))) : List CToken := (encodeSites p).map siteTok

/-! ## The sources lie below the public variables -/

theorem srcBelow_reflN (n : ℕ) : SrcBelow (reflN (d := d) n) := by
  intro o ho i hi
  simp only [reflN, List.mem_map, List.mem_range] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  cases hi
  simpa [reflN] using hj

theorem srcBelow_shift {src : List (Option ℕ)} {N : ℕ} (h : ∀ o ∈ src, ∀ i ∈ o, i < N) :
    ∀ o ∈ shiftSrc 1 src, ∀ i ∈ o, i < N + 1 := by
  intro o ho i hi
  simp only [shiftSrc, List.mem_map] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  cases o' with
  | none => cases hi
  | some j =>
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hi
      have := h (some j) ho' j rfl
      omega

theorem srcBelow_chain {n : ℕ} {S : CouponSignature n} :
    ∀ c : CExpr S, SrcBelow (chainSrc c, (chainForced c : List (Option (Fin d))))
  | .tensor l rest => by
      have ih : SrcBelow (chainSrc rest, (chainForced rest : List (Option (Fin d)))) := srcBelow_chain rest
      intro o ho i hi
      simp only [chainSrc, chainForced] at ho ⊢
      split_ifs at ho ⊢ with hl
      · rcases List.mem_cons.mp ho with rfl | ho
        · cases hi; simp
        · simpa using srcBelow_shift ih o ho i hi
      · rcases List.mem_cons.mp ho with rfl | ho
        · cases hi
        · exact ih o ho i hi
  | .identity _ | .table _ _ _ | .occ _ | .comp _ _ | .cup _ | .cap _ | .read _ | .select _ => by
      intro o ho; simp [chainSrc] at ho

/-! ## The streams -/

/-- A stream of sites and its tokens: the tokens are those of the stream, the stream is well formed and reads as the
sites. -/
def StreamOf (p : List (Option ℕ) × List (Option (Fin d))) (t : List CToken) : Prop :=
  ∃ s : List (SiteEntry d), t = s.map siteTok ∧ SiteWF 0 s ∧ decodeSites s = p

theorem streamOf_lit {p : List (Option ℕ) × List (Option (Fin d))} (h : SrcBelow p) : StreamOf p (siteLit p) :=
  ⟨encodeSites p, rfl, siteWF_encodeSites p h, decodeSites_encodeSites p h⟩

theorem streamOf_nil : StreamOf (d := d) ([], []) [] := ⟨[], rfl, trivial, rfl⟩

theorem streamOf_append {p q : List (Option ℕ) × List (Option (Fin d))} {t u : List CToken}
    (hp : StreamOf p t) (hq : StreamOf q u) : StreamOf (catSites p q) (t ++ u) := by
  obtain ⟨s, rfl, ws, rfl⟩ := hp
  obtain ⟨s', rfl, ws', rfl⟩ := hq
  exact ⟨s ++ s', by simp, siteWF_append s s' 0 ws ws', decodeSites_append s s' ws'⟩

/-- The sites read off the tokens of a stream. -/
def decodeToks (t : List CToken) : List (Option ℕ) × List (Option (Fin d)) := decodeSites (t.map tokSite)

theorem decodeToks_of_streamOf {p : List (Option ℕ) × List (Option (Fin d))} {t : List CToken}
    (h : StreamOf p t) : decodeToks t = p := by
  obtain ⟨s, rfl, -, rfl⟩ := h
  rw [decodeToks, map_tokSite_siteTok]

/-! ## Literal streams -/

/-- The stream of one kept variable: a public variable and its private copy. -/
def pairLit : List CToken := [siteTok (d := d) (.pub none), siteTok (d := d) (.priv (some 1))]

/-- The stream of `n` kept variables. -/
def reflLit (n : ℕ) : List CToken := (List.replicate n (pairLit (d := d))).flatten

theorem streamOf_pairLit : StreamOf (reflN (d := d) 1) (pairLit (d := d)) :=
  ⟨[.pub none, .priv (some 1)], rfl, ⟨le_refl _, le_refl _, trivial⟩, rfl⟩

theorem reflN_succ (n : ℕ) : reflN (d := d) (n + 1) = catSites (reflN 1) (reflN n) := by
  unfold reflN
  rw [refl_catSites 1 n, Nat.add_comm]

theorem streamOf_reflLit : ∀ n : ℕ, StreamOf (reflN (d := d) n) (reflLit (d := d) n)
  | 0 => streamOf_nil
  | n + 1 => by
      rw [reflN_succ]
      simpa [reflLit, List.replicate_succ] using streamOf_append streamOf_pairLit (streamOf_reflLit n)

/-- The stream of an added variable. -/
def addLit : List CToken := [siteTok (d := d) (.priv none)]

theorem streamOf_addLit : StreamOf (d := d) ([none], []) (addLit (d := d)) := ⟨[.priv none], rfl, trivial, rfl⟩

/-- **The stream of a chain of legs read by one reader layer**: a kept variable at every leg carrying a variable,
an added variable at every other leg. -/
def chainLit {n : ℕ} {S : CouponSignature n} : CExpr S → List CToken
  | .tensor l rest => (if isReadLeg l then pairLit (d := d) else addLit (d := d)) ++ chainLit rest
  | _ => []

theorem streamOf_chainLit {n : ℕ} {S : CouponSignature n} :
    ∀ c : CExpr S, StreamOf (chainSrc c, (chainForced c : List (Option (Fin d)))) (chainLit (d := d) c)
  | .tensor l rest => by
      have ih : StreamOf (chainSrc rest, (chainForced rest : List (Option (Fin d)))) (chainLit (d := d) rest) :=
        streamOf_chainLit rest
      simp only [chainSrc, chainForced, chainLit]
      by_cases hl : isReadLeg l = true
      · simp only [hl, ↓reduceIte]
        have := streamOf_append (streamOf_pairLit (d := d)) ih
        simpa [catSites, reflN] using this
      · simp only [hl, Bool.false_eq_true, ↓reduceIte]
        have := streamOf_append (streamOf_addLit (d := d)) ih
        simpa [catSites] using this
  | .identity _ | .table _ _ _ | .occ _ | .comp _ _ | .cup _ | .cap _ | .read _ | .select _ => streamOf_nil

/-- An optional stream of an optional pair of sites: wherever the sites are given, the tokens are a stream of
them. -/
def OptStream (o : Option (List (Option ℕ) × List (Option (Fin d)))) (t : Option (List CToken)) : Prop :=
  ∀ p, o = some p → ∃ u, t = some u ∧ StreamOf p u

/-! ## The templates -/

section Templates

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (ws : WordProgram)

/-- **The literal stream of a fixed tensor read at its outputs**: the kept variables of its source, its kept
occurrence, the chain of its outputs. -/
def fixedSiteLit (i : ℕ) (u v : Word) : List CToken :=
  reflLit (d := d) (CExpr.varKinds (Cat.readsAt ws (leg i 0) 0 u)).length ++
    (pairLit (d := d) ++ chainLit (d := d) (Cat.readsAt ws (leg i 0) u.length v))

theorem streamOf_fixedSiteLit (i : ℕ) (u v : Word) :
    StreamOf (fixedPairSites (d := d) Cat leg ws i u v) (fixedSiteLit (d := d) Cat leg ws i u v) :=
  streamOf_append (streamOf_reflLit _) (streamOf_append (streamOf_reflLit 1) (streamOf_chainLit _))

/-- **The site segment of a side of a rotation**: the kept variables of the transport past the ports, or the node of
the given expression. -/
def siteSeg : Seg → Seg
  | .inl t => .inl ((t.flatMap (tokKinds P.R.letters)).flatMap fun _ => pairLit (d := d))
  | .inr a => .inr a

/-- The tokens of a segment over the tokens of the earlier nodes. -/
def segTok (envT : ℕ → Option (List CToken)) : Seg → Option (List CToken)
  | .inl t => some t
  | .inr a => envT a

theorem sideConst_eq (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) :
    Cat.sideConst ws D ok wires tgtWires =
      if ok && Cat.sideIsCore ws D wires tgtWires then some (Cat.sideCore ws D wires tgtWires (.identity (0, false)))
      else none := by
  unfold PlusCatalogue.sideConst
  cases ok with
  | false => simp
  | true =>
      cases hc : Cat.sideIsCore ws D wires tgtWires with
      | true =>
          rw [if_pos ⟨rfl, sideCore_of_isCore Cat ws hc _ _⟩]
          simp only [Bool.true_and, ↓reduceIte]
          rw [sideCore_of_isCore Cat ws hc (.cup (0, false))]
      | false =>
          rw [if_neg]
          · simp
          · rintro ⟨-, h⟩
            rw [sideCore_of_not_isCore Cat ws hc, sideCore_of_not_isCore Cat ws hc] at h
            cases h

theorem flatMap_const_reflLit {α : Type} (l : List α) : (l.flatMap fun _ => pairLit (d := d)) = reflLit (d := d) l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [reflLit, List.replicate_succ, ih]

theorem optStream_side {envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d)))}
    {envT : ℕ → Option (List CToken)} (h : ∀ j, OptStream (envS j) (envT j)) (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgtWires : List Item) (a : ℕ) :
    OptStream (rotSideSites Cat ws D ok wires tgtWires (envS a))
      (segTok envT (siteSeg (P := P) (d := d) (Cat.sideSeg ws D ok wires tgtWires a))) := by
  unfold rotSideSites
  rw [sideConst_eq]
  unfold PlusCatalogue.sideSeg
  cases hc : (ok && Cat.sideIsCore ws D wires tgtWires)
  · simp only [Bool.false_eq_true, ↓reduceIte, siteSeg, segTok]
    exact h a
  · simp only [↓reduceIte, siteSeg, segTok]
    intro p hp
    simp only [Option.some.injEq] at hp
    subst hp
    refine ⟨_, rfl, ?_⟩
    rw [flatMap_tokKinds, List.flatMap_map, flatMap_const_reflLit]
    simpa using streamOf_reflLit (d := d) (CExpr.varKinds (Cat.sideCore ws D wires tgtWires (.identity (0, false)))).length

theorem assemble_some_segs (envT : ℕ → Option (List CToken)) (segs : List Seg) :
    assemble (some segs) envT = (segs.mapM (segTok envT)).map List.flatten := by
  unfold assemble
  rw [Option.bind_some]
  congr 2

theorem assemble_segs3 (envT : ℕ → Option (List CToken)) (a b c : Seg) :
    assemble (some [a, b, c]) envT =
      (segTok envT a).bind fun x => (segTok envT b).bind fun y => (segTok envT c).map fun z => x ++ y ++ z := by
  rw [assemble_some_segs]
  simp only [List.mapM_cons, List.mapM_nil]
  cases segTok envT a <;> cases segTok envT b <;> cases segTok envT c <;> simp

variable (legs : ℕ → Option (List Item × List Item)) (detT : ℕ → RTree → ℕ → Option (List Seg))

/-- **The template of the site stream of a node**: a literal at a fixed tensor, a transport, a cup, an identity and a
detached tree (`detT`), the streams of the earlier nodes it reads at every other node, in the order of the sites. -/
def siteTemplate (i : ℕ) : ENode → Option (List Seg)
  | .fixed t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).map fun _ =>
      [.inl (fixedSiteLit (d := d) Cat leg ws i (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)))]
  | .fixedMap t s g => (Cat.fixed t (legWord ws s) (legWord ws g)).map fun _ =>
      [.inl (fixedSiteLit (d := d) Cat leg ws i (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)))]
  | .detached t w => detT i t w
  | .cup _ => some [.inl []]
  | .ident _ => some [.inl []]
  | .transport _ _ _ => some [.inl (pairLit (d := d))]
  | .rotMap tR tL j k =>
      (legs tR).bind fun lR => (legs tL).bind fun lL => (legs j).bind fun lJ =>
        (splitItems ws k lJ.2).bind fun cJ =>
          (splitItems ws ((itemsWord ws lR.1).length - k) lR.1).bind fun cR =>
            (splitItems ws ((itemsWord ws lL.1).length - k) lL.1).bind fun cL =>
              (splitItems ws k lL.2).bind fun cLt => (splitItems ws k lR.2).map fun cRt =>
                [siteSeg (P := P) (d := d) (Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1
                    cLt.2 tL),
                  siteSeg (P := P) (d := d) (Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1
                    cRt.2 tR),
                  .inr j]
  | .juxt a b => some [.inr a, .inr b]
  | .mtensor a b => some [.inr a, .inr b]
  | .placeCup _ a _ => some [.inr a]
  | .rotate a _ => some [.inr a]
  | .close a _ _ => some [.inr a]
  | .apply m a => some [.inr a, .inr m]
  | .mcomp a b => some [.inr a, .inr b]
  | .scalar _ a => some [.inr a]
  | .bend a _ => some [.inr a]

theorem assemble_one (envT : ℕ → Option (List CToken)) (a : ℕ) :
    assemble (some [.inr a]) envT = envT a := by
  cases h : envT a <;> simp [assemble, h]

theorem assemble_two (envT : ℕ → Option (List CToken)) (a b : ℕ) :
    assemble (some [.inr a, .inr b]) envT = (envT a).bind fun x => (envT b).map fun y => x ++ y := by
  cases ha : envT a <;> cases hb : envT b <;> simp [assemble, ha, hb]

theorem assemble_three (envT : ℕ → Option (List CToken)) (a b c : ℕ) :
    assemble (some [.inr a, .inr b, .inr c]) envT =
      (envT a).bind fun x => (envT b).bind fun y => (envT c).map fun z => x ++ y ++ z := by
  cases ha : envT a <;> cases hb : envT b <;> cases hc : envT c <;> simp [assemble, ha, hb, hc]

theorem assemble_lit (envT : ℕ → Option (List CToken)) (t : List CToken) :
    assemble (some [.inl t]) envT = some t := by
  simp [assemble]

theorem optStream_one {envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d)))}
    {envT : ℕ → Option (List CToken)} (h : ∀ j, OptStream (envS j) (envT j)) (a : ℕ) :
    OptStream (envS a) (assemble (some [.inr a]) envT) := by
  rw [assemble_one]; exact h a

theorem optStream_two {envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d)))}
    {envT : ℕ → Option (List CToken)} (h : ∀ j, OptStream (envS j) (envT j)) (a b : ℕ) :
    OptStream ((envS a).bind fun x => (envS b).map fun y => catSites x y) (assemble (some [.inr a, .inr b]) envT) := by
  intro p hp
  obtain ⟨x, hx, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨u, hu, su⟩ := h a x hx
  obtain ⟨v, hv, sv⟩ := h b y hy
  exact ⟨u ++ v, by rw [assemble_two, hu, hv]; rfl, streamOf_append su sv⟩

/-- **The template of a node gives the stream of its sites** from the streams of the earlier nodes, when the detached
trees do. -/
theorem optStream_siteTemplate (Ev : EvalData (P := P)) (K : RecordKit)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (r : Record)
    (hdet : ∀ i t w (envT : ℕ → Option (List CToken)),
      OptStream (pairNodeSites Cat leg r.program isl legs (fun _ => none)
        (Cat.nodePlus r.program leg K legs (fun _ => none) i (.detached t w))
        (evalIsland Cat Ev K leg r i t w) i (.detached t w)) (assemble (detT i t w) envT))
    (envS : ℕ → Option (List (Option ℕ) × List (Option (Fin d)))) (envT : ℕ → Option (List CToken))
    (h : ∀ j, OptStream (envS j) (envT j)) (envProgram envV : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (e : ENode) :
    OptStream (pairNodeSites Cat leg r.program isl legs envS (Cat.nodePlus r.program leg K legs envProgram i e)
        (evalNode Cat Ev K leg r legs envV i e) i e)
      (assemble (siteTemplate (d := d) Cat leg r.program legs detT i e) envT) := by
  cases e with
  | fixed t s g =>
      intro p hp
      simp only [pairNodeSites] at hp
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
      refine ⟨_, ?_, streamOf_fixedSiteLit Cat leg r.program i _ _⟩
      simp [siteTemplate, hk, assemble]
  | fixedMap t s g =>
      intro p hp
      simp only [pairNodeSites] at hp
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hp
      refine ⟨_, ?_, streamOf_fixedSiteLit Cat leg r.program i _ _⟩
      simp [siteTemplate, hk, assemble]
  | detached t w => exact hdet i t w envT
  | cup _ =>
      intro p hp
      simp only [pairNodeSites, Option.some.injEq] at hp
      subst hp
      exact ⟨[], by simp [siteTemplate, assemble], streamOf_nil⟩
  | ident _ =>
      intro p hp
      simp only [pairNodeSites, Option.some.injEq] at hp
      subst hp
      exact ⟨[], by simp [siteTemplate, assemble], streamOf_nil⟩
  | transport _ _ _ =>
      intro p hp
      simp only [pairNodeSites, Option.some.injEq] at hp
      subst hp
      exact ⟨_, by simp [siteTemplate, assemble], streamOf_pairLit⟩
  | rotMap tR tL j k =>
      intro p hp
      simp only [pairNodeSites, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨lR, hlR, lL, hlL, lJ, hlJ, cJ, hcJ, cR, hcR, cL, hc_l, cLt, hcLt, cRt, hcRt, xL, hxL, xR, hxR, xJ, hJ,
        rfl⟩ := hp
      obtain ⟨u, hu, su⟩ := optStream_side Cat r.program h _ _ _ _ tL xL hxL
      obtain ⟨v, hv, sv⟩ := optStream_side Cat r.program h _ _ _ _ tR xR hxR
      obtain ⟨w, hw, sw⟩ := h j xJ hJ
      refine ⟨u ++ v ++ w, ?_, streamOf_append (streamOf_append su sv) sw⟩
      simp only [siteTemplate, hlR, hlL, hlJ, hcJ, hcR, hc_l, hcLt, hcRt, Option.bind_some, Option.map_some]
      rw [assemble_segs3, hu, hv]
      simp [segTok, hw]
  | juxt a b => exact optStream_two h a b
  | mtensor a b => exact optStream_two h a b
  | placeCup _ a _ => exact optStream_one h a
  | rotate a _ => exact optStream_one h a
  | close a _ _ => exact optStream_one h a
  | apply m a => exact optStream_two h a m
  | mcomp a b => exact optStream_two h a b
  | scalar _ a => exact optStream_one h a
  | bend a _ => exact optStream_one h a

/-- **Along the expressions of a record the templates give the streams of the sites of the joint recursion.** -/
theorem siteFromT_spec (Ev : EvalData (P := P)) (K : RecordKit)
    (isl : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d)))
    (r : Record)
    (hdet : ∀ i t w (envT : ℕ → Option (List CToken)),
      OptStream (pairNodeSites Cat leg r.program isl legs (fun _ => none)
        (Cat.nodePlus r.program leg K legs (fun _ => none) i (.detached t w))
        (evalIsland Cat Ev K leg r i t w) i (.detached t w)) (assemble (detT i t w) envT)) :
    ∀ (es : List ENode) (i : ℕ) acc (accT : List (Option (List CToken))), accT.length = acc.2.2.length →
      (∀ j, OptStream (acc.2.2.getD j none) (accT.getD j none)) →
      ∀ j, OptStream ((jointFrom Cat Ev K leg isl r legs i acc es).2.2.getD j none)
        ((plusFromT (siteTemplate (d := d) Cat leg r.program legs detT) i accT es).getD j none)
  | [], _, _, _, _, h => h
  | e :: es, i, acc, accT, hl, h => by
      simp only [jointFrom, plusFromT]
      refine siteFromT_spec Ev K isl r hdet es (i + 1) _ _ (by simp [hl]) ?_
      intro j
      rw [getD_append_last, getD_append_last, hl]
      by_cases hj : j < acc.2.2.length
      · rw [if_pos hj, if_pos hj]; exact h j
      · by_cases hj2 : j = acc.2.2.length
        · rw [if_neg hj, if_pos hj2, if_neg hj, if_pos hj2]
          exact optStream_siteTemplate Cat leg legs detT Ev K isl r hdet _ _ h _ _ i e
        · intro p hp
          rw [if_neg hj, if_neg hj2] at hp
          cases hp

end Templates

end SymPlGH.Paper.Section14Record
