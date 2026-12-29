"""Optional local timing check. Serve public/ and pass its origin and browser.

Example with Python Playwright and its Firefox binary installed:
    python3 ci/check-sluice-startup.py http://localhost:8000 firefox
"""
import argparse
import time

from playwright.sync_api import sync_playwright

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('origin')
parser.add_argument('browser', choices=['firefox', 'chromium'])
parser.add_argument('--executable')
args = parser.parse_args()

with sync_playwright() as playwright:
    browser = getattr(playwright, args.browser).launch(executable_path=args.executable)
    for trial in range(3):
        page = browser.new_page()
        requests = []
        page.on('request', lambda request: requests.append(request.url))
        start = time.monotonic()
        page.goto(args.origin.rstrip('/') + '/js/sluice/', timeout=5000)
        page.locator('#play').click(timeout=5000)
        assert page.locator('#play').inner_text() == 'Pause'
        canvas = page.locator('canvas')
        # Compare the board around a horizontal move before the first tick.
        before = canvas.evaluate('canvas => canvas.toDataURL()')
        page.keyboard.press('ArrowRight')
        assert canvas.evaluate('canvas => canvas.toDataURL()') != before
        elapsed = time.monotonic() - start
        print(f'{args.browser} {browser.version} trial {trial + 1}: {elapsed:.3f}s')
        assert elapsed < 5
        assert not any('/sluice/tools/' in url for url in requests)
        page.close()
    browser.close()
