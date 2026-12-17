---
title: Terminal Latency in QEMU
date: 2026-12-17
tags: ["terminal", "latency", "benchmark", "wayland", "xorg"]
subtitle: Measuring Key-to-Character Latency on Xorg and Wayland
categories:
  - Computer Science
---

This is a follow-up to my [2024 terminal latency benchmark](/terminal-latency/). The original used Typometer on a ThinkPad running Arch Linux. These measurements use a Debian 13 guest under QEMU software emulation. They are a separate experiment, not an update to the original numbers.

## Method

A small C program injected keystrokes and checked when the resulting character became visible. On Xorg it used XTEST for input and XGetImage for pixel readback. On Wayland it injected input through Sway's virtual keyboard and checked the first captured frame showing the character, using a headless output configured at 60 Hz. Neither method measures physical keyboard or display latency. The different capture methods also mean that an Xorg result and a Wayland result are not directly comparable.

## Results

The table shows exact tested builds, mostly Debian packages rather than the latest upstream releases. For each terminal it keeps the run with the lowest measured 95th percentile (p95) and reports the mean from that same run. This is a best-observed result, not a pooled estimate. Terminals without a valid timing are omitted.

| Terminal | Tested build | Display server | Mean (ms) | p95 (ms) |
| --- | --- | --- | ---: | ---: |
| Xterm | `398-1` | Xorg | 3.37 | 5.59 |
| st | `0.9.2-1` | Xorg | 5.88 | 8.01 |
| Alacritty | `0.15.1-3` | Xorg | 8.67 | 16.20 |
| GNOME Terminal | `3.56.2-2` | Xorg | 11.34 | 16.96 |
| Sakura | `3.8.9-1` | Xorg | 11.19 | 17.07 |
| LXTerminal | `0.4.1-1` | Xorg | 12.25 | 17.73 |
| Foot | `1.21.0-2` | Wayland (Sway) | 16.51 | 17.99 |
| MATE Terminal | `1.26.1-1+b1` | Xorg | 13.17 | 18.04 |
| PuTTY pterm | `0.83-3` | Xorg | 13.41 | 20.92 |
| urxvt | `9.31-3+b2` | Xorg | 19.87 | 22.95 |
| Xfce Terminal | `1.1.4-1` | Xorg | 14.32 | 23.28 |
| Ptyxis | `48.5-1~deb13u1` | Wayland (Sway) | 22.76 | 24.54 |
| Termit | `3.1-3+b1` | Xorg | 19.91 | 27.01 |
| QTerminal | `2.1.0-1` | Xorg | 24.70 | 28.87 |
| Terminator | `2.1.4-4` | Xorg | 21.04 | 29.43 |
| GNOME Console | `48.0.1-2+b1` | Xorg | 18.60 | 30.20 |
| Konsole | `4:25.04.2-1` | Xorg | 24.65 | 33.41 |
| Deepin Terminal | `5.9.51+dfsg-1+b1` | Xorg | 43.96 | 48.75 |
| Zutty | `0.16.2.20241020+dfsg1-1` | Xorg | 52.31 | 62.34 |

Xterm had the lowest observed p95 among the listed Xorg results. Foot had the lowest p95 in both native Wayland batches. Those results describe the tested guest and capture methods; they do not establish which terminal or display server is faster on native hardware.
