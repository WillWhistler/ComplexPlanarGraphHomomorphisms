module

public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The pieces of the expansion have their words

Over the program of the expansion, when every letter of its words is a letter of the datum listed by the catalogue
(`PlusCatalogue.WordsListed`): the identity of a list of ports goes from its word to its word (`typed_idPorts`); the
cup of a list of ports from the empty word to its word followed by the word of the dual list (`typed_cupPorts`); the
cap from the word of the dual list followed by its word to the empty word (`typed_capPorts`); and the crossings of a
colour letter with a list of ports move the colour letter across its word (`typed_crossLeft`, `typed_crossRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

theorem dualWord_dualWord (w : Word) : WordNode.dualWord (WordNode.dualWord w) = w := by
  simp [WordNode.dualWord, List.map_reverse, List.reverse_reverse, Function.comp_def]

theorem portWordAt_flip (ws : WordProgram) (p : ℕ × Bool) :
    portWordAt ws (p.1, !p.2) = WordNode.dualWord (portWordAt ws p) := by
  rcases p with ⟨q, b⟩
  cases b <;> simp [portWordAt, dualWord_dualWord]

namespace PlusCatalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The word of a list of ports over the program of the expansion, in the letters of the datum. -/
def pw (ps : List (ℕ × Bool)) : List (Fin P.R.letters) := ps.flatMap (portW P.X (Cat.plusProgram ws))

theorem pw_nil : Cat.pw ws [] = [] := rfl

theorem pw_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
    Cat.pw ws (p :: ps) = portW P.X (Cat.plusProgram ws) p ++ Cat.pw ws ps := rfl

theorem pw_append (ps qs : List (ℕ × Bool)) : Cat.pw ws (ps ++ qs) = Cat.pw ws ps ++ Cat.pw ws qs := by
  simp [pw]

theorem dualPorts_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
    dualPorts (p :: ps) = dualPorts ps ++ [(p.1, !p.2)] := by
  simp [dualPorts]

theorem pw_dualPorts (ps : List (ℕ × Bool)) :
    Cat.pw ws (dualPorts ps) = (WordNode.dualWord (ps.flatMap (portWordAt (Cat.plusProgram ws)))).map P.X.letterOf := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rw [dualPorts_cons, pw_append, ih]
      simp [pw, portW, portWordAt_flip, List.flatMap_cons, WordNode.dualWord_append]

/-- **Every word of the program of the expansion is in the listed letters of the datum.** -/
def WordsListed : Prop := ∀ i, ∀ a ∈ (Cat.plusProgram ws).word i, a ∈ Cat.letters

variable {Cat ws}

theorem portWordAt_listed (h : Cat.WordsListed ws) (p : ℕ × Bool) :
    ∀ a ∈ portWordAt (Cat.plusProgram ws) p, a ∈ Cat.letters := by
  intro a ha
  rcases p with ⟨q, b⟩
  cases b
  · exact h q a ha
  · simp only [portWordAt, ite_true, WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨⟨a', o⟩, hm, rfl⟩ := ha
    exact Cat.letters_dual _ (h q (a', o) hm)

theorem typed_idPorts (ps : List (ℕ × Bool)) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.idPorts ws ps) (Cat.pw ws ps) (Cat.pw ws ps) := by
  induction ps with
  | nil =>
      refine typed_congr (typed_identity _) ?_ ?_ <;>
        simp [portW, portWordAt, Cat.word_emptyAddr, pw]
  | cons p ps ih =>
      cases ps with
      | nil => exact typed_congr (typed_identity p) (by simp [pw]) (by simp [pw])
      | cons q qs =>
          exact typed_congr (typed_tensor (typed_identity p) ih) rfl rfl

theorem cup_isSome (h : Cat.WordsListed ws) (p : ℕ × Bool) : (P.X.cup (portWordAt (Cat.plusProgram ws) p)).isSome :=
  Cat.cup_some _ (portWordAt_listed h p)

theorem cap_isSome (h : Cat.WordsListed ws) (p : ℕ × Bool) : (P.X.cap (portWordAt (Cat.plusProgram ws) p)).isSome :=
  Cat.cap_some _ (portWordAt_listed h p)

theorem portW_flip (p : ℕ × Bool) :
    portW P.X (Cat.plusProgram ws) (p.1, !p.2) =
      (WordNode.dualWord (portWordAt (Cat.plusProgram ws) p)).map P.X.letterOf := by
  simp [portW, portWordAt_flip]

theorem typed_cup1 (h : Cat.WordsListed ws) (p : ℕ × Bool) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.cup p) []
      (portW P.X (Cat.plusProgram ws) p ++ portW P.X (Cat.plusProgram ws) (p.1, !p.2)) :=
  typed_congr (typed_cup p (cup_isSome h p)) rfl (by simp [portW, portWordAt_flip])

theorem typed_cap1 (h : Cat.WordsListed ws) (p : ℕ × Bool) :
    CExpr.Typed P.X (Cat.plusProgram ws) (.cap p)
      (portW P.X (Cat.plusProgram ws) (p.1, !p.2) ++ portW P.X (Cat.plusProgram ws) p) [] :=
  typed_congr (typed_cap p (cap_isSome h p)) (by simp [portW, portWordAt_flip]) rfl

theorem typed_cupPorts (h : Cat.WordsListed ws) (ps : List (ℕ × Bool)) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.cupPorts ws ps) [] (Cat.pw ws ps ++ Cat.pw ws (dualPorts ps)) := by
  induction ps with
  | nil =>
      refine typed_congr (typed_identity _) ?_ ?_ <;>
        simp [portW, portWordAt, Cat.word_emptyAddr, pw, dualPorts]
  | cons p ps ih =>
      cases ps with
      | nil =>
          exact typed_congr (typed_cup1 h p) rfl (by simp [pw, dualPorts])
      | cons q qs =>
          refine typed_congr (typed_comp (typed_cup1 h p)
            (typed_congr (typed_tensor (typed_identity p) (typed_tensor ih (typed_identity (p.1, !p.2))))
              (by simp) rfl)) rfl ?_
          rw [dualPorts_cons p, pw_append, pw_cons]
          simp [pw]

theorem typed_capPorts (h : Cat.WordsListed ws) (ps : List (ℕ × Bool)) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.capPorts ws ps) (Cat.pw ws (dualPorts ps) ++ Cat.pw ws ps) [] := by
  induction ps with
  | nil =>
      refine typed_congr (typed_identity _) ?_ ?_ <;>
        simp [portW, portWordAt, Cat.word_emptyAddr, pw, dualPorts]
  | cons p ps ih =>
      cases ps with
      | nil =>
          exact typed_congr (typed_cap1 h p) (by simp [pw, dualPorts]) rfl
      | cons q qs =>
          refine typed_congr (typed_comp (typed_tensor (typed_idPorts _)
            (typed_tensor (typed_cap1 h p) (typed_idPorts _))) ih) ?_ rfl
          rw [dualPorts_cons p, pw_append, pw_cons]
          simp [pw]

/-- A port of a node before the duals. -/
def PortOK (Cat : PlusCatalogue P) (ws : WordProgram) (p : ℕ × Bool) : Prop :=
  p.1 < Cat.n1 ws ∧ ∀ a ∈ portWordAt (Cat.plusProgram ws) p, a.1 ∈ Cat.oldNames

theorem word_portNode (Cat : PlusCatalogue P) (ws : WordProgram) (q : ℕ) (hq : q < Cat.n1 ws) (b : Bool) :
    (Cat.plusProgram ws).word (Cat.portNode ws q b) = portWordAt (Cat.plusProgram ws) (q, b) := by
  cases b
  · simp [portNode, portWordAt]
  · simp [portNode, portWordAt, Cat.word_dualAddr ws q hq]

theorem portW_colourPort (Cat : PlusCatalogue P) (ws : WordProgram) (s c : Bool) :
    portW P.X (Cat.plusProgram ws) (Cat.colourPort ws s c) = [P.X.letterOf (Cat.colourLetter s c)] := by
  simp [portW, portWordAt, colourPort, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c)]


theorem typed_crossP (h : Cat.WordsListed ws) (s : Bool) (p : ℕ × Bool) (hp : Cat.PortOK ws p) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossProgram ws s false p)
      (portW P.X (Cat.plusProgram ws) p ++ [P.X.letterOf (Cat.colourLetter s false)])
      (P.X.letterOf (Cat.colourLetter s false) :: portW P.X (Cat.plusProgram ws) p) := by
  have e1 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false true, false) =
      portWordAt (Cat.plusProgram ws) p ++ [Cat.colourLetter s false] := by
    simp [portWordAt, Cat.word_catAddr ws p.1 hp.1, Cat.word_portNode ws p.1 hp.1]
  have e2 : portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false false, false) =
      Cat.colourLetter s false :: portWordAt (Cat.plusProgram ws) p := by
    simp [portWordAt, Cat.word_catAddr ws p.1 hp.1, Cat.word_portNode ws p.1 hp.1]
  have hs : (P.X.table Cat.crossLabel (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false true, false))
      (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws p.1 p.2 s false false, false))).isSome := by
    rw [e1, e2]
    have := Cat.cross_some s (portWordAt (Cat.plusProgram ws) p) hp.2
    simpa [colourLetter] using this
  exact typed_congr (typed_table _ _ _ hs) (by rw [e1]; simp [portW]) (by rw [e2]; simp [portW])

theorem portOK_flip {p : ℕ × Bool} (hp : Cat.PortOK ws p) : Cat.PortOK ws (p.1, !p.2) := by
  refine ⟨hp.1, fun a ha => ?_⟩
  rw [portWordAt_flip] at ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨⟨a', o⟩, hm, rfl⟩ := ha
  exact hp.2 (a', o) hm

theorem typed_crossPinv (h : Cat.WordsListed ws) (s : Bool) (p : ℕ × Bool) (hp : Cat.PortOK ws p) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossPinv ws s false p)
      (P.X.letterOf (Cat.colourLetter s false) :: portW P.X (Cat.plusProgram ws) p)
      (portW P.X (Cat.plusProgram ws) p ++ [P.X.letterOf (Cat.colourLetter s false)]) := by
  have hc := Cat.portW_colourPort ws s false
  have t1 := typed_tensor (typed_cup1 h p) (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws)
    (Cat.colourPort ws s false)) (typed_identity p))
  have t2 := typed_tensor (typed_identity p) (typed_tensor (typed_crossP h s (p.1, !p.2) (portOK_flip hp))
    (typed_identity (X := P.X) (ws := Cat.plusProgram ws) p))
  have t3 := typed_tensor (typed_identity p) (typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws)
    (Cat.colourPort ws s false)) (typed_cap1 h p))
  rw [hc] at t1 t3
  refine typed_congr (typed_comp t1 (typed_comp (typed_congr t2 (by simp) rfl) (typed_congr t3 (by simp) rfl)))
    (by simp) (by simp)

theorem typed_crossLeft1 (h : Cat.WordsListed ws) (s : Bool) (p : ℕ × Bool) (hp : Cat.PortOK ws p) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossLeft1 ws s false p)
      (portW P.X (Cat.plusProgram ws) p ++ [P.X.letterOf (Cat.colourLetter s false)])
      (P.X.letterOf (Cat.colourLetter s false) :: portW P.X (Cat.plusProgram ws) p) :=
  typed_crossP h s p hp

theorem typed_crossRight1 (h : Cat.WordsListed ws) (s : Bool) (p : ℕ × Bool) (hp : Cat.PortOK ws p) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossRight1 ws s false p)
      (P.X.letterOf (Cat.colourLetter s false) :: portW P.X (Cat.plusProgram ws) p)
      (portW P.X (Cat.plusProgram ws) p ++ [P.X.letterOf (Cat.colourLetter s false)]) :=
  typed_crossPinv h s p hp

theorem typed_crossLeftRev (h : Cat.WordsListed ws) (s : Bool) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, Cat.PortOK ws q) →
      CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossLeftRev ws s false qs)
        (Cat.pw ws qs.reverse ++ [P.X.letterOf (Cat.colourLetter s false)])
        (P.X.letterOf (Cat.colourLetter s false) :: Cat.pw ws qs.reverse)
  | [], _ => typed_congr (typed_identity _) (by rw [Cat.portW_colourPort ws s false]; rfl)
      (by rw [Cat.portW_colourPort ws s false]; rfl)
  | q :: rest, hq => by
      have t1 := typed_tensor (typed_idPorts (Cat := Cat) (ws := ws) rest.reverse)
        (typed_crossLeft1 h s q (hq q (List.mem_cons_self ..)))
      have t2 := typed_tensor (typed_crossLeftRev h s rest (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')))
        (typed_identity (X := P.X) (ws := Cat.plusProgram ws) q)
      refine typed_congr (typed_comp t1 (typed_congr t2 (by simp) rfl)) ?_ ?_
      · simp [List.reverse_cons, pw_append, pw]
      · simp [List.reverse_cons, pw_append, pw]

theorem typed_crossLeft (h : Cat.WordsListed ws) (s : Bool) (ps : List (ℕ × Bool))
    (hps : ∀ q ∈ ps, Cat.PortOK ws q) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossLeft ws s false ps)
      (Cat.pw ws ps ++ [P.X.letterOf (Cat.colourLetter s false)]) (P.X.letterOf (Cat.colourLetter s false) :: Cat.pw ws ps) := by
  have := typed_crossLeftRev h s ps.reverse (fun q hq => hps q (List.mem_reverse.mp hq))
  simpa [crossLeft] using this

theorem typed_crossRight (h : Cat.WordsListed ws) (s : Bool) :
    ∀ ps : List (ℕ × Bool), (∀ q ∈ ps, Cat.PortOK ws q) →
      CExpr.Typed P.X (Cat.plusProgram ws) (Cat.crossRight ws s false ps)
        (P.X.letterOf (Cat.colourLetter s false) :: Cat.pw ws ps) (Cat.pw ws ps ++ [P.X.letterOf (Cat.colourLetter s false)])
  | [], _ => typed_congr (typed_identity _) (by rw [Cat.portW_colourPort ws s false]; rfl)
      (by rw [Cat.portW_colourPort ws s false]; rfl)
  | p :: ps, hp => by
      have t1 := typed_tensor (typed_crossRight1 h s p (hp p (List.mem_cons_self ..)))
        (typed_idPorts (Cat := Cat) (ws := ws) ps)
      have t2 := typed_tensor (typed_identity (X := P.X) (ws := Cat.plusProgram ws) p)
        (typed_crossRight h s ps (fun q hq => hp q (List.mem_cons_of_mem _ hq)))
      refine typed_congr (typed_comp t1 (typed_congr t2 (by simp) rfl)) ?_ ?_
      · simp [pw]
      · simp [pw]

theorem typed_readsAt (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram ws) (lg o a) [P.X.letterOf a] [P.X.letterOf a]) :
    ∀ (offset : ℕ) (w : Word), (∀ a ∈ w, a ∈ Cat.letters) →
      CExpr.Typed P.X (Cat.plusProgram ws) (Cat.readsAt ws lg offset w) (w.map P.X.letterOf) (w.map P.X.letterOf)
  | _, [], _ => typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_emptyAddr])
      (by simp [portW, portWordAt, Cat.word_emptyAddr])
  | offset, a :: rest, hw =>
      typed_tensor (hlg offset a (hw a (List.mem_cons_self ..)))
        (typed_readsAt lg hlg (offset + 1) rest (fun b hb => hw b (List.mem_cons_of_mem _ hb)))

theorem typed_wrapOcc (lg : ℕ → Letter → CExpr P.R.signature)
    (hlg : ∀ o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram ws) (lg o a) [P.X.letterOf a] [P.X.letterOf a])
    (k : Fin P.R.signature.coupons) (u v : Word) (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (hin : P.R.signature.input k = u.map P.X.letterOf) (hout : P.R.signature.output k = v.map P.X.letterOf) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) (u.map P.X.letterOf) (v.map P.X.letterOf) :=
  typed_comp (typed_readsAt lg hlg 0 u hu)
    (typed_comp (typed_congr (typed_occ k) hin hout) (typed_readsAt lg hlg _ v hv))

theorem typed_stdLeg (starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) (ha : a ∈ Cat.letters) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.stdLeg ws starts i j o a) [P.X.letterOf a] [P.X.letterOf a] := by
  unfold stdLeg
  split
  · exact typed_read _
  · exact typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr ws a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr ws a ha])

theorem typed_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) (i j o : ℕ) (a : Letter) (ha : a ∈ Cat.letters) :
    CExpr.Typed P.X (Cat.plusProgram ws) (Cat.stdLegS ws sel starts i j o a) [P.X.letterOf a] [P.X.letterOf a] := by
  unfold stdLegS
  split
  · exact typed_select _
  · exact typed_stdLeg starts i j o a ha

end PlusCatalogue

end SymPlGH.Paper.Section14Record
