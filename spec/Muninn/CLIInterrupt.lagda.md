# CLIInterrupt

A foreground reindex records outstanding work before starting. On Ctrl-C
the foreground command exits with status 130. Closing its session releases
the advisory lock. A running watcher can finish eligible work on a later scan.
Without a watcher, the obligation survives until the watcher starts or the
user requests reindexing again. A separate explicit pause remains effective.
The first equality protects all durable fields. The second shows that an
authorized running job can still advance after the interruption.

```agda
{-# OPTIONS --safe #-}
module Muninn.CLIInterrupt where

import Muninn.CatalogInputs as I
import Muninn.IndexWorkControl as Control
open import Data.Maybe using (just)
open import Data.Bool using (true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Model (Progress Results Temporary : Set) where
  module Work = Control.Model Progress Results Temporary

  command : I.ControlInput I.interrupt → Work.State → Work.State
  command id = Work.interrupt

  preserves : ∀ id before → command id before ≡ before
  preserves id = Work.handoffPreservesState

  continues : ∀ id progress results temporary next output →
    Work.advance next output (command id (Work.state true
      (just (Work.work Work.running progress)) results temporary)) ≡
    Work.state true (just (Work.work Work.running next)) output temporary
  continues id progress results temporary next output = refl

```
