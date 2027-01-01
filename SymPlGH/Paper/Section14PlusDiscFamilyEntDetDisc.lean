module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetTop
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetAll
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetBelow
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetTotal
public import SymPlGH.Paper.Section14PlusDiscFamilyVarText
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetLookup

/-! # Typed entries of a detached tree in the linked disc -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (U : ℕ × ℕ → Prop) (yT yD : List (Fin d))
  (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐅" => fun (t : Disc Letter (Section14Composite.Piece P)) => flatten Cat r.program (t.term 𝐊)
local notation "𝐈" => inPC T P.X (𝐖)
local notation "𝐎" => outPC T P.X (𝐖)
local notation "𝐱" => Record.xAt Cat K r
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
variable {Cat K r leg cands ext T code act U yT yD Δr} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {extCov : ℕ → ℕ → List ℕ → ℕ × ℕ → Prop}

local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐄" => (Record.letterEs' Cat K r leg cands ext r.rootNode 0).1

set_option maxHeartbeats 4500000 in
theorem Record.entInvDisc_detached_of (code : RT.Perms ↪ Fin d) {i o : ℕ} {t : RTree} {w : ℕ}
    (hw : WrapNodeAt Cat K r i o) (he : r.exprs[i]? = some (.detached t w))
    (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hdr : PartsDen Cat r.program (Δr.term 𝐊))
    (hleg : ∀ j o a, rleg i j o a = leg i j o a)
    (hE : ∀ o sub, ext i o sub = Record.detachedLetterEs Cat K r leg cands i o sub)
    (hext : ∀ base oT tag args x y, extMap base oT tag args x = some y → extCov oT tag args x)
    (hap : 𝐄.Pairwise (CoverApart extCov))
    (hmap1 : ∀ base o args x, extMap base o rotOneTag args x = extMapOne base o rotOneTag args x)
    (hUl : ∀ x, U x → LeafLet 𝐖 (Record.plusD Cat K r) 0 x)
    (hU : ∀ x, U x → colAt Cat r.program (leavesFrom (Record.plusD Cat K r) 0) x = false)
    (hB : Backward r.program) (hNB : t.NodesBelow r.program.length)
    (hlet : LetTyped P.X 𝐖 (𝐱 i))
    (htree : ∀ s j oT G, Record.DetSubEnt Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr
      i s t j oT G) :
    Record.EntInvDisc Cat K r leg cands ext extMap T 𝐈 𝐎 P.X U Δr i o := by
  intro iT vbT lT hT Pth F σ E' hlink iD vbD lD hD hl
  subst hl
  obtain ⟨m, l, incl, one, tm, two, jt, hsrc, hl, hI, hO, htm, h2, hx⟩ := Record.xAt_detached hw he
  have hl0 := hlink
  obtain ⟨Δ0, hΔ0, -⟩ := hl0
  obtain ⟨incl', one', two', dt, jd, hI', hO', hdt, h2', hΔeq⟩ := Record.detached_discEq he hsrc hΔ0
  have hocc : ∀ j, Cat.occAt r.program leg i j = Cat.occAt r.program (rleg) i j := by
    intro j
    have : leg i j = rleg i j := funext fun o => funext fun a => (hleg j o a).symm
    funext k u v
    simp only [PlusCatalogue.occAt, this]
  rw [hocc] at hI' hO' h2'
  rw [hI, Option.some.injEq] at hI'
  rw [hO, Option.some.injEq] at hO'
  have hjd : jt = jd := treeMap_detTree_snd Cat r.program (rleg) leg i (Cat.side m) t 2 _ htm hdt
  subst hI' hO' hjd
  rw [h2, Option.some.injEq] at h2'
  subst h2'
  subst hΔeq
  obtain ⟨hLi, hLo, hL2, -⟩ := Record.detNode_tensors (code := code) hact hσc hI hO h2
  have hps := detEntPorts (Cat := Cat) hNB hl
  have htot := detTreeImg_total hB hNB htm (Record.gapPlan Cat K r)
  have hlet' : LetTyped P.X 𝐖 (detachedE Cat r.program (Cat.side m) (Cat.ports r.program (dualItems l))
      incl one tm two) := hx ▸ hlet
  have hout := entDetOut hlet' hps
  obtain ⟨hnoA, hnoB, hnoA2, -⟩ := Record.detNode_colour hU hw hx hO
  obtain ⟨Fdt, Ed', Wp, s', τ, fdt, hwr, hfam, hdtH, hστ, hroot', hlmTop, hlmTree⟩ :=
    Record.detached_histLm (extCov := extCov) (Δr := Δr) he hsrc hl hΔ0 hE hext hap hmap1 hlink
  -- the places of the disc of the node
  have hdF := hfam.partsDen hdr
  have hF := famDiscAt_compressedSub (Cat := Cat) (r := r) hfam
  have hbaseG : compressedBase (𝐜𝐃) (Pth ++ Wp) 0 = compressedBase (𝐅 F) Wp (compressedBase (𝐜𝐃) Pth 0) :=
    compressedBase_append_of _ _ _ _ _ hF
  obtain ⟨iG, hG⟩ := EndWrap.posAtL_at code hact hone hσ hwr hdF _ _ _ _ hD
  rw [← hbaseG] at hG
  have hGt : 𝐅 (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
      (.disc Fdt .nil)) = .comp (detTopE Cat r.program (Cat.side m) incl one two)
        (.tensor (𝐅 Fdt) (flatten Cat r.program (.ident []))) := rfl
  rw [hGt] at hG
  have hsubG : compressedSub (𝐜𝐃) (Pth ++ Wp) = some (.comp (detTopE Cat r.program (Cat.side m) incl one two)
      (.tensor (𝐅 Fdt) (flatten Cat r.program (.ident [])))) := by
    rw [compressedSub_append_bind, hF, ← hGt]; exact EndWrap.sub hwr
  have hbL : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compL]) 0 = compressedBase (𝐜𝐃) (Pth ++ Wp) 0 := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  have hbT : compressedBase (𝐜𝐃) (Pth ++ Wp ++ [Step.compR, Step.tens_l]) 0 =
      compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + leafCount (detTopE Cat r.program (Cat.side m) incl one two) := by
    rw [compressedBase_append_of _ _ _ _ _ hsubG]; simp [compressedBase]
  -- the tree at its place
  have hxE : 𝐱 i = detachedE Cat r.program (Cat.side m) (Cat.ports r.program (dualItems l)) incl one tm two := hx
  have hLB : letterBound 𝐖 tm ≤ letterBound 𝐖 (𝐱 i) := by
    rw [hxE]; unfold detachedE
    simp only [letterBound_comp, letterBound_tensor]; omega
  have hLC : leafCount (𝐱 i) = leafCount incl + 1 + leafCount one + leafCount tm + 2 +
      leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
      leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) := by
    rw [hxE]; unfold detachedE; simp only [leafCount]; omega
  have hsubdt : ∀ p, ((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
      (.disc dt .nil)).term 𝐊).sub ([Step.compR, Step.tens_l] ++ p) = (dt.term 𝐊).sub p := by
    intro p
    have : ((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one two)))
        (.disc dt .nil)).term 𝐊).sub [Step.compR, Step.tens_l] = some (dt.term 𝐊) := by
      simp [Disc.term, Body.term, Term.sub]
    rw [Term.sub_append _ _ _ _ this]
  have him : ∀ x : ℕ × ℕ, o + leafCount incl + 1 + leafCount one ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm →
      detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o x =
        (detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
          (Record.gapPlan Cat K r) [] x).map (dimgPre [Step.compR, Step.tens_l]) := by
    intro x h1 h2
    rw [detNodeImg_tree Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega) (by omega)]
    rw [show o + (Cat.wl m).length + 10 = o + leafCount incl + 1 + leafCount one by omega]
    rw [← detTreeImg_pre Cat r.program (rleg) i (Cat.side m) t 2 _ _ [Step.compR, Step.tens_l] [] x, List.append_nil]
  have hsubset : ∀ e ∈ detSubEntries Cat r tm dt (o + leafCount incl + 1 + leafCount one)
      (detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
        (Record.gapPlan Cat K r) []),
      e ∈ (Record.detEntries Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o).filterMap (stripE [Step.compR, Step.tens_l]) := by
    intro e he'
    have hu := detSubEntries_under (Cat := Cat) (r := r) (tm := 𝐱 i) (oT := o)
      (im := detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o)
      [Step.compR, Step.tens_l] (by omega) (by omega) hLB him hsubdt e he'
    obtain ⟨e0, he0, k1, k2, k3⟩ := hu
    have he0' : e0 ∈ Record.detEntries Cat K r i t m l _ o := he0
    have hn0 := detEntries_pos_nil he0'
    have hn := detSubEntries_pos_nil he'
    have hs := mem_stripE (pre := [Step.compR, Step.tens_l]) (p := e.2.2.1) he0' hn0
      (by rw [hn0, hn] at k1; simpa using k1)
    have : e = (([] : List Step), e0.2.1, (e.2.2.1, e0.2.2.2)) := by
      rw [k2, k3, ← hn]
    rw [this]; exact hs
  obtain ⟨E'', hdt'', hE''⟩ := DiscInsE.sub hsubset hdtH
  have hlinkT : Record.DetSubLink Cat K r leg cands ext Δr dt
      (detSubEntries Cat r tm dt (o + leafCount incl + 1 + leafCount one)
        (detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
          (Record.gapPlan Cat K r) [])) (Pth ++ Wp ++ [Step.compR, Step.tens_l]) Fdt τ E'' :=
    ⟨(hfam.trans' (EndWrap.famDiscAt hwr)).trans' (.bodyL (.disc .self)), hdt'', fun e he' => hroot' e (hE'' e he')⟩
  have hinv := htree (Cat.side m) 2 (o + leafCount incl + 1 + leafCount one) (Record.gapPlan Cat K r) tm jt dt jt
    htm hdt
  -- the places of the tree
  have hT' : PosAtL 𝐎 1 (Record.plusD Cat K r) (detachedE Cat r.program (Cat.side m) (Cat.ports r.program (dualItems l))
      incl one tm two) o iT vbT lT := hxE ▸ hT
  obtain ⟨hCLf, hIYf⟩ := Record.detached_lookup hps hU hUl hT'.posAt hout
  unfold detachedE at hT'
  have hTt := hT'.compR.compL.tens_r.tens_l.compR
  have hDt := hG.compR.tens_l
  rw [← hbT] at hDt
  have hoB : 𝐎 (.identity (Cat.colourPort r.program (Cat.side m) false)) = 1 :=
    outPC_colW hσc (by rw [(identity_colourPort_letters (Cat := Cat) (ws := r.program) _ _).2]; exact colW_single _ _)
  have hoE : 𝐎 (flatten Cat r.program (.ident [])) = 1 := by
    show wordPerm T.σ (outLettersC P.X 𝐖 (Cat.idPorts r.program [])) = 1
    rw [(rot_idPorts_letters (Cat := Cat) (ws := r.program) []).2]
    simp [PlusCatalogue.pws]
  have e1 : permLift (1 : H) lT = lT := by simp [permLift]
  rw [hoB, e1] at hTt
  rw [hoE, e1] at hDt
  obtain ⟨hJ, -⟩ := hinv _ _ _ hTt _ _ _ _ hlinkT _ _ _ hDt rfl
  -- the letter map at the letters of the node
  have hBnd : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount (𝐱 i) → x.2 < letterBound 𝐖 (𝐱 i) :=
    fun x hu h1 h2 => (leafLet_of_node hT.posAt hUl hu h1 h2).bound
  have hatTop : isAtomB (((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl one
      two))) (.disc dt .nil)).term 𝐊).sub [Step.compL]) = true := by
    simp [Disc.term, Term.sub, isAtomB]
  have hlmC : ∀ x : ℕ × ℕ, U x → o ≤ x.1 → x.1 < o + leafCount incl + 1 + leafCount one →
      𝐌 x = (compressedBase (𝐜𝐃) (Pth ++ Wp) 0 + (x.1 - o), x.2) := by
    intro x hu h1 h2
    have himg : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o x = some ([Step.compL], x.1 - o, x.2) := by
      unfold Record.detImgAt
      rw [detNodeImg_top Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm h1 (by omega)]
      simp only [Option.filter, hatTop, ite_true]
    rw [hlmTop x _ _ h1 (by rw [hLC]; omega) (hBnd x hu h1 (by rw [hLC]; omega)) himg, hbL]
  have hfront : ∀ (y : ℕ × ℕ) (g : ℕ) (a : (ℕ × ℕ) × Bool),
      (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a →
      detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l)) o y =
        detFrontImg Cat r.program (rleg) i (Cat.side m) t (o + leafCount incl + 1 + leafCount one)
          (Record.gapPlan Cat K r) g →
      o ≤ y.1 → y.1 < o + leafCount (𝐱 i) → y.2 < letterBound 𝐖 (𝐱 i) → 𝐌 y = 𝐌 a.1 := by
    intro y g a ha hy h1 h2 h3
    obtain ⟨dI, hdI⟩ := htot _ g a ha
    obtain ⟨p, at0, hp, hat⟩ := detTreeImg_atom Cat r.program (rleg) leg i (Cat.side m) t 2 2 _
      (Record.gapPlan Cat K r) [] dt jt hdt a.1 dI hdI
    simp only [List.nil_append] at hp
    have hT2 : detTreeImg Cat r.program (rleg) i (Cat.side m) t 2 (o + leafCount incl + 1 + leafCount one)
        (Record.gapPlan Cat K r) [Step.compR, Step.tens_l] a.1 = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      rw [show [Step.compR, Step.tens_l] = [Step.compR, Step.tens_l] ++ ([] : List Step) from rfl,
        detTreeImg_pre Cat r.program (rleg) i (Cat.side m) t 2 _ _ [Step.compR, Step.tens_l] [] a.1, hdI]
      simp [dimgPre, hp]
    have hflt : ∀ z, detNodeImg Cat r.program (rleg) i m t (Record.gapPlan Cat K r) (Cat.ports r.program (dualItems l))
        o z = some ([Step.compR, Step.tens_l] ++ p, dI.2) →
        Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
          (Cat.wl m) incl one two))) (.disc dt .nil)) o z = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      intro z hz
      unfold Record.detImgAt
      rw [hz]
      have hA : isAtomB (((Disc.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m) (Cat.wl m) incl
          one two))) (.disc dt .nil)).term 𝐊).sub ([Step.compR, Step.tens_l] ++ p)) = true := by
        rw [hsubdt, hat]; rfl
      simp only [Option.filter, hA, ite_true]
    have hyI : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o y = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      apply hflt
      rw [hy]
      unfold detFrontImg
      rw [htm]
      simp [ha, hT2]
    have hla := leafLet_runTgt 𝐖 tm _ a.1 (List.mem_map.mpr ⟨a, List.mem_of_getElem? ha, rfl⟩)
    obtain ⟨ha1, ha2⟩ := hla.range
    have haI : Record.detImgAt Cat K r i t m l (.local (Cat.wl m) (some (.atom (topPiece Cat r.program (Cat.side m)
        (Cat.wl m) incl one two))) (.disc dt .nil)) o a.1 = some ([Step.compR, Step.tens_l] ++ p, dI.2) := by
      apply hflt
      rw [him a.1 ha1 ha2, hdI]
      simp [dimgPre, hp]
    rw [hlmTree y p dI.2.1 dI.2.2 h1 h2 h3 hyI,
      hlmTree a.1 p dI.2.1 dI.2.2 (by omega) (by rw [hLC]; omega) (by have := hla.bound; omega) haI]
  have hlmCL : ∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) →
      ∃ g a, crossLeftIdx Cat r.program (Cat.side m) false (Cat.ports r.program (dualItems l)).reverse
          (o + leafCount incl + 1 + leafCount one + leafCount tm + 2) x = some g ∧
        (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a ∧ 𝐌 x = 𝐌 a.1 := by
    intro x hu h1 h2
    obtain ⟨g, a, hg, ha⟩ := hCLf x hu h1 h2
    refine ⟨g, a, hg, ha, ?_⟩
    refine hfront x g a ha ?_ (by omega) (by rw [hLC]; omega) (hBnd x hu (by omega) (by rw [hLC]; omega))
    rw [detNodeImg_cl Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega) (by omega)]
    rw [show o + (Cat.wl m).length + 10 = o + leafCount incl + 1 + leafCount one by omega, hg]
    rfl
  have hlmIY : ∀ x : ℕ × ℕ, U x → o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two ≤ x.1 →
      x.1 < o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two +
        leafCount (Cat.idPorts r.program (Cat.ports r.program (dualItems l))) →
      ∃ g a, identsLetter (portLens 𝐖 (Cat.ports r.program (dualItems l)))
          (x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
            leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) +
            leafCount two)) x.2 = some g ∧
        (runTgt 𝐖 tm (o + leafCount incl + 1 + leafCount one))[g]? = some a ∧ 𝐌 x = 𝐌 a.1 := by
    intro x hu h1 h2
    obtain ⟨g, a, hg, ha⟩ := hIYf x hu h1 h2
    refine ⟨g, a, hg, ha, ?_⟩
    refine hfront x g a ha ?_ (by omega) (by rw [hLC]; omega) (hBnd x hu (by omega) (by rw [hLC]; omega))
    rw [detNodeImg_iy Cat r.program (rleg) i m t (Record.gapPlan Cat K r) _ o htm (by omega)]
    rw [show o + (Cat.wl m).length + 10 = o + leafCount incl + 1 + leafCount one by omega]
    rw [show x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
      leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + 5) =
      x.1 - (o + leafCount incl + 1 + leafCount one + leafCount tm + 2 +
        leafCount (Cat.crossLeft r.program (Cat.side m) false (Cat.ports r.program (dualItems l))) + leafCount two)
      by omega, hg]
    rfl
  obtain ⟨hC, hY⟩ := Record.entSim_detFront hJ hσc hps hout hlmCL hlmIY
  rw [hxE]
  exact Record.entSim_detached_top hU h2 hT' hG.compL hoB hnoA hnoB hnoA2 hlmC
    (fun x a hu ha => hJ x a (Or.inl hu) ha) hC hY


end SymPlGH.Paper.Section14Record
